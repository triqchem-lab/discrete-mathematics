{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45Part2GF3
-- M55 重条目分册 45 的树的第 2 部分（860 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy45DataGF3; 主模块 TensorRankLeaves3Heavy45GF3 把各部分接回去并给出 V₄₅-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45Part2GF3 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (TB)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBacktrackGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3 using (Bc₅; X₅; Y₅; eqBc₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₀; V₁₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45DataGF3

--------------------------------------------------------------------------------
-- 树的第 2 部分: 860 片叶子, 1 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (12), 860 片叶子
--   叶 1457: 路径 (12, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1457 : Fin 3 → Fin 1
s₄₅ₗ1457 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1458: 路径 (12, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1458 : Fin 3 → Fin 1
s₄₅ₗ1458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1459: 路径 (12, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1459 : Fin 3 → Fin 1
s₄₅ₗ1459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1460: 路径 (12, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1460 : Fin 3 → Fin 1
s₄₅ₗ1460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1461: 路径 (12, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1461 : Fin 1 → Fin 1
s₄₅ₗ1461 = (λ { fzero → fzero })

--   叶 1462: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1462 : Fin 1 → Fin 1
s₄₅ₗ1462 = (λ { fzero → fzero })

--   叶 1463: 路径 (12, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1463 : Fin 3 → Fin 1
s₄₅ₗ1463 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1464: 路径 (12, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1464 : Fin 3 → Fin 1
s₄₅ₗ1464 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1465: 路径 (12, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1465 : Fin 3 → Fin 1
s₄₅ₗ1465 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1466: 路径 (12, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1466 : Fin 3 → Fin 1
s₄₅ₗ1466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1467: 路径 (12, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1467 : Fin 1 → Fin 1
s₄₅ₗ1467 = (λ { fzero → fzero })

--   叶 1468: 路径 (12, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1468 : Fin 1 → Fin 1
s₄₅ₗ1468 = (λ { fzero → fzero })

--   叶 1469: 路径 (12, 4, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1469 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1469 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1469 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1469 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1469 fzero fzero = refl
orth₄₅ₗ1469 fzero (fsuc fzero) = refl
orth₄₅ₗ1469 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1469 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1469 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1469 = line-bound≡ B₄₅ A₄₅ₗ1469 9 refl

--   叶 1470: 路径 (12, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1470 : Fin 3 → Fin 1
s₄₅ₗ1470 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1471: 路径 (12, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1471 : Fin 3 → Fin 1
s₄₅ₗ1471 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1472: 路径 (12, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1472 : Fin 3 → Fin 1
s₄₅ₗ1472 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1473: 路径 (12, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1473 : Fin 3 → Fin 1
s₄₅ₗ1473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1474: 路径 (12, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1474 : Fin 1 → Fin 1
s₄₅ₗ1474 = (λ { fzero → fzero })

--   叶 1475: 路径 (12, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1475 : Fin 1 → Fin 1
s₄₅ₗ1475 = (λ { fzero → fzero })

--   叶 1476: 路径 (12, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1476 : Fin 3 → Fin 1
s₄₅ₗ1476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1477: 路径 (12, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1477 : Fin 3 → Fin 1
s₄₅ₗ1477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1478: 路径 (12, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1478 : Fin 3 → Fin 1
s₄₅ₗ1478 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1479: 路径 (12, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1479 : Fin 3 → Fin 1
s₄₅ₗ1479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1480: 路径 (12, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1480 : Fin 1 → Fin 1
s₄₅ₗ1480 = (λ { fzero → fzero })

--   叶 1481: 路径 (12, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1481 : Fin 1 → Fin 1
s₄₅ₗ1481 = (λ { fzero → fzero })

--   叶 1482: 路径 (12, 5, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1482 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1482 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1482 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1482 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1482 fzero fzero = refl
orth₄₅ₗ1482 fzero (fsuc fzero) = refl
orth₄₅ₗ1482 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1482 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1482 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1482 = line-bound≡ B₄₅ A₄₅ₗ1482 9 refl

--   叶 1483: 路径 (12, 5, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1483 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1483 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1483 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1483 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1483 fzero fzero = refl
orth₄₅ₗ1483 fzero (fsuc fzero) = refl
orth₄₅ₗ1483 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1483 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1483 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1483 = line-bound≡ B₄₅ A₄₅ₗ1483 9 refl

--   叶 1484: 路径 (12, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1484 : Fin 3 → Fin 1
s₄₅ₗ1484 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1485: 路径 (12, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1485 : Fin 3 → Fin 1
s₄₅ₗ1485 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1486: 路径 (12, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1486 : Fin 3 → Fin 1
s₄₅ₗ1486 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1487: 路径 (12, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1487 : Fin 3 → Fin 1
s₄₅ₗ1487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1488: 路径 (12, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1488 : Fin 1 → Fin 1
s₄₅ₗ1488 = (λ { fzero → fzero })

--   叶 1489: 路径 (12, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1489 : Fin 1 → Fin 1
s₄₅ₗ1489 = (λ { fzero → fzero })

--   叶 1490: 路径 (12, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1490 : Fin 3 → Fin 1
s₄₅ₗ1490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1491: 路径 (12, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1491 : Fin 3 → Fin 1
s₄₅ₗ1491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1492: 路径 (12, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1492 : Fin 3 → Fin 1
s₄₅ₗ1492 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1493: 路径 (12, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1493 : Fin 3 → Fin 1
s₄₅ₗ1493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1494: 路径 (12, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1494 : Fin 1 → Fin 1
s₄₅ₗ1494 = (λ { fzero → fzero })

--   叶 1495: 路径 (12, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1495 : Fin 1 → Fin 1
s₄₅ₗ1495 = (λ { fzero → fzero })

--   叶 1496: 路径 (12, 6, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1496 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1496 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1496 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1496 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1496 fzero fzero = refl
orth₄₅ₗ1496 fzero (fsuc fzero) = refl
orth₄₅ₗ1496 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1496 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1496 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1496 = line-bound≡ B₄₅ A₄₅ₗ1496 9 refl

--   叶 1497: 路径 (12, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1497 : Fin 3 → Fin 1
s₄₅ₗ1497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1498: 路径 (12, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1498 : Fin 3 → Fin 1
s₄₅ₗ1498 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1499: 路径 (12, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1499 : Fin 3 → Fin 1
s₄₅ₗ1499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1500: 路径 (12, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1500 : Fin 3 → Fin 1
s₄₅ₗ1500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1501: 路径 (12, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1501 : Fin 1 → Fin 1
s₄₅ₗ1501 = (λ { fzero → fzero })

--   叶 1502: 路径 (12, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1502 : Fin 1 → Fin 1
s₄₅ₗ1502 = (λ { fzero → fzero })

--   叶 1503: 路径 (12, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1503 : Fin 3 → Fin 1
s₄₅ₗ1503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1504: 路径 (12, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1504 : Fin 3 → Fin 1
s₄₅ₗ1504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1505: 路径 (12, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1505 : Fin 3 → Fin 1
s₄₅ₗ1505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1506: 路径 (12, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1506 : Fin 3 → Fin 1
s₄₅ₗ1506 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1507: 路径 (12, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1507 : Fin 1 → Fin 1
s₄₅ₗ1507 = (λ { fzero → fzero })

--   叶 1508: 路径 (12, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1508 : Fin 1 → Fin 1
s₄₅ₗ1508 = (λ { fzero → fzero })

--   叶 1509: 路径 (12, 6, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1509 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1509 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1509 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1509 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1509 fzero fzero = refl
orth₄₅ₗ1509 fzero (fsuc fzero) = refl
orth₄₅ₗ1509 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1509 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1509 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1509 = line-bound≡ B₄₅ A₄₅ₗ1509 9 refl

--   叶 1510: 路径 (12, 6, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1510 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1510 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1510 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1510 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1510 fzero fzero = refl
orth₄₅ₗ1510 fzero (fsuc fzero) = refl
orth₄₅ₗ1510 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1510 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1510 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1510 = line-bound≡ B₄₅ A₄₅ₗ1510 9 refl

--   叶 1511: 路径 (12, 6, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1511 : Fin 3 → Fin 1
s₄₅ₗ1511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1512: 路径 (12, 6, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1512 : Fin 3 → Fin 1
s₄₅ₗ1512 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1513: 路径 (12, 6, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1513 : Fin 3 → Fin 1
s₄₅ₗ1513 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1514: 路径 (12, 6, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1514 : Fin 3 → Fin 1
s₄₅ₗ1514 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1515: 路径 (12, 6, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1515 : Fin 1 → Fin 1
s₄₅ₗ1515 = (λ { fzero → fzero })

--   叶 1516: 路径 (12, 6, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1516 : Fin 1 → Fin 1
s₄₅ₗ1516 = (λ { fzero → fzero })

--   叶 1517: 路径 (12, 6, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1517 : Fin 3 → Fin 1
s₄₅ₗ1517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1518: 路径 (12, 6, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1518 : Fin 3 → Fin 1
s₄₅ₗ1518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1519: 路径 (12, 6, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1519 : Fin 3 → Fin 1
s₄₅ₗ1519 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1520: 路径 (12, 6, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1520 : Fin 3 → Fin 1
s₄₅ₗ1520 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1521: 路径 (12, 6, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1521 : Fin 1 → Fin 1
s₄₅ₗ1521 = (λ { fzero → fzero })

--   叶 1522: 路径 (12, 6, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1522 : Fin 1 → Fin 1
s₄₅ₗ1522 = (λ { fzero → fzero })

--   叶 1523: 路径 (12, 6, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1523 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1523 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1523 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1523 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1523 fzero fzero = refl
orth₄₅ₗ1523 fzero (fsuc fzero) = refl
orth₄₅ₗ1523 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1523 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1523 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1523 = line-bound≡ B₄₅ A₄₅ₗ1523 9 refl

--   叶 1524: 路径 (12, 6, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1524 : Fin 3 → Fin 1
s₄₅ₗ1524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1525: 路径 (12, 6, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1525 : Fin 3 → Fin 1
s₄₅ₗ1525 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1526: 路径 (12, 6, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1526 : Fin 3 → Fin 1
s₄₅ₗ1526 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1527: 路径 (12, 6, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1527 : Fin 3 → Fin 1
s₄₅ₗ1527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1528: 路径 (12, 6, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1528 : Fin 1 → Fin 1
s₄₅ₗ1528 = (λ { fzero → fzero })

--   叶 1529: 路径 (12, 6, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1529 : Fin 1 → Fin 1
s₄₅ₗ1529 = (λ { fzero → fzero })

--   叶 1530: 路径 (12, 6, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1530 : Fin 3 → Fin 1
s₄₅ₗ1530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1531: 路径 (12, 6, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1531 : Fin 3 → Fin 1
s₄₅ₗ1531 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1532: 路径 (12, 6, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1532 : Fin 3 → Fin 1
s₄₅ₗ1532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1533: 路径 (12, 6, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1533 : Fin 3 → Fin 1
s₄₅ₗ1533 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1534: 路径 (12, 6, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1534 : Fin 1 → Fin 1
s₄₅ₗ1534 = (λ { fzero → fzero })

--   叶 1535: 路径 (12, 6, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1535 : Fin 1 → Fin 1
s₄₅ₗ1535 = (λ { fzero → fzero })

--   叶 1536: 路径 (12, 6, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1536 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1536 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1536 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1536 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1536 fzero fzero = refl
orth₄₅ₗ1536 fzero (fsuc fzero) = refl
orth₄₅ₗ1536 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1536 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1536 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1536 = line-bound≡ B₄₅ A₄₅ₗ1536 9 refl

--   叶 1537: 路径 (12, 6, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1537 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1537 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1537 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1537 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1537 fzero fzero = refl
orth₄₅ₗ1537 fzero (fsuc fzero) = refl
orth₄₅ₗ1537 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1537 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1537 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1537 = line-bound≡ B₄₅ A₄₅ₗ1537 9 refl

--   叶 1538: 路径 (12, 6, 6, 6), 选格 [1, 2, 3], 平面, 块 6; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1538 : Fin 3 → Fin 1
s₄₅ₗ1538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1539: 路径 (12, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1539 : Fin 3 → Fin 1
s₄₅ₗ1539 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1540: 路径 (12, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1540 : Fin 3 → Fin 1
s₄₅ₗ1540 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1541: 路径 (12, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1541 : Fin 3 → Fin 1
s₄₅ₗ1541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1542: 路径 (12, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1542 : Fin 3 → Fin 1
s₄₅ₗ1542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1543: 路径 (12, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1543 : Fin 1 → Fin 1
s₄₅ₗ1543 = (λ { fzero → fzero })

--   叶 1544: 路径 (12, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1544 : Fin 1 → Fin 1
s₄₅ₗ1544 = (λ { fzero → fzero })

--   叶 1545: 路径 (12, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1545 : Fin 3 → Fin 1
s₄₅ₗ1545 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1546: 路径 (12, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1546 : Fin 3 → Fin 1
s₄₅ₗ1546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1547: 路径 (12, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1547 : Fin 3 → Fin 1
s₄₅ₗ1547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1548: 路径 (12, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1548 : Fin 3 → Fin 1
s₄₅ₗ1548 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1549: 路径 (12, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1549 : Fin 1 → Fin 1
s₄₅ₗ1549 = (λ { fzero → fzero })

--   叶 1550: 路径 (12, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1550 : Fin 1 → Fin 1
s₄₅ₗ1550 = (λ { fzero → fzero })

--   叶 1551: 路径 (12, 7, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1551 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1551 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1551 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1551 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1551 fzero fzero = refl
orth₄₅ₗ1551 fzero (fsuc fzero) = refl
orth₄₅ₗ1551 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1551 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1551 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1551 = line-bound≡ B₄₅ A₄₅ₗ1551 9 refl

--   叶 1552: 路径 (12, 7, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1552 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1552 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1552 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1552 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1552 fzero fzero = refl
orth₄₅ₗ1552 fzero (fsuc fzero) = refl
orth₄₅ₗ1552 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1552 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1552 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1552 = line-bound≡ B₄₅ A₄₅ₗ1552 9 refl

--   叶 1553: 路径 (12, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1553 : Fin 3 → Fin 1
s₄₅ₗ1553 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1554: 路径 (12, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1554 : Fin 3 → Fin 1
s₄₅ₗ1554 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1555: 路径 (12, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1555 : Fin 3 → Fin 1
s₄₅ₗ1555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1556: 路径 (12, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1556 : Fin 3 → Fin 1
s₄₅ₗ1556 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1557: 路径 (12, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1557 : Fin 1 → Fin 1
s₄₅ₗ1557 = (λ { fzero → fzero })

--   叶 1558: 路径 (12, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1558 : Fin 1 → Fin 1
s₄₅ₗ1558 = (λ { fzero → fzero })

--   叶 1559: 路径 (12, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1559 : Fin 3 → Fin 1
s₄₅ₗ1559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1560: 路径 (12, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1560 : Fin 3 → Fin 1
s₄₅ₗ1560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1561: 路径 (12, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1561 : Fin 3 → Fin 1
s₄₅ₗ1561 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1562: 路径 (12, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1562 : Fin 3 → Fin 1
s₄₅ₗ1562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1563: 路径 (12, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1563 : Fin 1 → Fin 1
s₄₅ₗ1563 = (λ { fzero → fzero })

--   叶 1564: 路径 (12, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1564 : Fin 1 → Fin 1
s₄₅ₗ1564 = (λ { fzero → fzero })

--   叶 1565: 路径 (12, 7, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1565 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1565 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1565 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1565 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1565 fzero fzero = refl
orth₄₅ₗ1565 fzero (fsuc fzero) = refl
orth₄₅ₗ1565 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1565 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1565 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1565 = line-bound≡ B₄₅ A₄₅ₗ1565 9 refl

--   叶 1566: 路径 (12, 7, 6, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1566 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1566 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1566 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1566 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1566 fzero fzero = refl
orth₄₅ₗ1566 fzero (fsuc fzero) = refl
orth₄₅ₗ1566 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1566 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1566 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1566 = line-bound≡ B₄₅ A₄₅ₗ1566 9 refl

--   叶 1567: 路径 (12, 7, 6, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1567 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1567 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1567 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1567 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1567 fzero fzero = refl
orth₄₅ₗ1567 fzero (fsuc fzero) = refl
orth₄₅ₗ1567 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1567 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1567 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1567 = line-bound≡ B₄₅ A₄₅ₗ1567 9 refl

--   叶 1568: 路径 (12, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1568 : Fin 2 → Fin 1
s₄₅ₗ1568 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1569: 路径 (12, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1569 : Fin 3 → Fin 1
s₄₅ₗ1569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1570: 路径 (12, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1570 : Fin 3 → Fin 1
s₄₅ₗ1570 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1571: 路径 (12, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1571 : Fin 3 → Fin 1
s₄₅ₗ1571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1572: 路径 (12, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1572 : Fin 3 → Fin 1
s₄₅ₗ1572 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1573: 路径 (12, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1573 : Fin 1 → Fin 1
s₄₅ₗ1573 = (λ { fzero → fzero })

--   叶 1574: 路径 (12, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1574 : Fin 1 → Fin 1
s₄₅ₗ1574 = (λ { fzero → fzero })

--   叶 1575: 路径 (12, 8, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1575 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1575 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1575 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1575 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1575 fzero fzero = refl
orth₄₅ₗ1575 fzero (fsuc fzero) = refl
orth₄₅ₗ1575 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1575 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1575 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1575 = line-bound≡ B₄₅ A₄₅ₗ1575 9 refl

--   叶 1576: 路径 (12, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1576 : Fin 3 → Fin 1
s₄₅ₗ1576 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1577: 路径 (12, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1577 : Fin 3 → Fin 1
s₄₅ₗ1577 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1578: 路径 (12, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1578 : Fin 3 → Fin 1
s₄₅ₗ1578 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1579: 路径 (12, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1579 : Fin 3 → Fin 1
s₄₅ₗ1579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1580: 路径 (12, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1580 : Fin 1 → Fin 1
s₄₅ₗ1580 = (λ { fzero → fzero })

--   叶 1581: 路径 (12, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1581 : Fin 1 → Fin 1
s₄₅ₗ1581 = (λ { fzero → fzero })

--   叶 1582: 路径 (12, 8, 5, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1582 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1582 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1582 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1582 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1582 fzero fzero = refl
orth₄₅ₗ1582 fzero (fsuc fzero) = refl
orth₄₅ₗ1582 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1582 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1582 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1582 = line-bound≡ B₄₅ A₄₅ₗ1582 9 refl

--   叶 1583: 路径 (12, 8, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1583 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1583 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1583 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1583 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1583 fzero fzero = refl
orth₄₅ₗ1583 fzero (fsuc fzero) = refl
orth₄₅ₗ1583 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1583 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1583 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1583 = line-bound≡ B₄₅ A₄₅ₗ1583 9 refl

--   叶 1584: 路径 (12, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1584 : Fin 3 → Fin 1
s₄₅ₗ1584 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1585: 路径 (12, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1585 : Fin 3 → Fin 1
s₄₅ₗ1585 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1586: 路径 (12, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1586 : Fin 3 → Fin 1
s₄₅ₗ1586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1587: 路径 (12, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1587 : Fin 3 → Fin 1
s₄₅ₗ1587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1588: 路径 (12, 8, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1588 : Fin 1 → Fin 1
s₄₅ₗ1588 = (λ { fzero → fzero })

--   叶 1589: 路径 (12, 8, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1589 : Fin 1 → Fin 1
s₄₅ₗ1589 = (λ { fzero → fzero })

--   叶 1590: 路径 (12, 8, 6, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1590 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1590 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1590 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1590 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1590 fzero fzero = refl
orth₄₅ₗ1590 fzero (fsuc fzero) = refl
orth₄₅ₗ1590 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1590 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1590 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1590 = line-bound≡ B₄₅ A₄₅ₗ1590 9 refl

--   叶 1591: 路径 (12, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1591 : Fin 3 → Fin 1
s₄₅ₗ1591 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1592: 路径 (12, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1592 : Fin 3 → Fin 1
s₄₅ₗ1592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1593: 路径 (12, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1593 : Fin 3 → Fin 1
s₄₅ₗ1593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1594: 路径 (12, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1594 : Fin 3 → Fin 1
s₄₅ₗ1594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1595: 路径 (12, 8, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1595 : Fin 1 → Fin 1
s₄₅ₗ1595 = (λ { fzero → fzero })

--   叶 1596: 路径 (12, 8, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1596 : Fin 1 → Fin 1
s₄₅ₗ1596 = (λ { fzero → fzero })

--   叶 1597: 路径 (12, 8, 6, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1597 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1597 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1597 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1597 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1597 fzero fzero = refl
orth₄₅ₗ1597 fzero (fsuc fzero) = refl
orth₄₅ₗ1597 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1597 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1597 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1597 = line-bound≡ B₄₅ A₄₅ₗ1597 9 refl

--   叶 1598: 路径 (12, 8, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1598 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1598 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1598 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1598 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1598 fzero fzero = refl
orth₄₅ₗ1598 fzero (fsuc fzero) = refl
orth₄₅ₗ1598 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1598 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1598 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1598 = line-bound≡ B₄₅ A₄₅ₗ1598 9 refl

--   叶 1599: 路径 (12, 8, 6, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1599 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1599 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1599 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1599 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1599 fzero fzero = refl
orth₄₅ₗ1599 fzero (fsuc fzero) = refl
orth₄₅ₗ1599 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1599 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1599 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1599 = line-bound≡ B₄₅ A₄₅ₗ1599 9 refl

--   叶 1600: 路径 (12, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1600 : Fin 3 → Fin 1
s₄₅ₗ1600 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1601: 路径 (12, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1601 : Fin 3 → Fin 1
s₄₅ₗ1601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1602: 路径 (12, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1602 : Fin 3 → Fin 1
s₄₅ₗ1602 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1603: 路径 (12, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1603 : Fin 3 → Fin 1
s₄₅ₗ1603 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1604: 路径 (12, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1604 : Fin 1 → Fin 1
s₄₅ₗ1604 = (λ { fzero → fzero })

--   叶 1605: 路径 (12, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1605 : Fin 1 → Fin 1
s₄₅ₗ1605 = (λ { fzero → fzero })

--   叶 1606: 路径 (12, 8, 7, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1606 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1606 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1606 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1606 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1606 fzero fzero = refl
orth₄₅ₗ1606 fzero (fsuc fzero) = refl
orth₄₅ₗ1606 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1606 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1606 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1606 = line-bound≡ B₄₅ A₄₅ₗ1606 9 refl

--   叶 1607: 路径 (12, 8, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1607 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1607 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1607 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1607 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1607 fzero fzero = refl
orth₄₅ₗ1607 fzero (fsuc fzero) = refl
orth₄₅ₗ1607 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1607 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1607 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1607 = line-bound≡ B₄₅ A₄₅ₗ1607 9 refl

--   叶 1608: 路径 (12, 8, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1608 : Fin 3 → Fin 1
s₄₅ₗ1608 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1609: 路径 (12, 8, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1609 : Fin 3 → Fin 1
s₄₅ₗ1609 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1610: 路径 (12, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1610 : Fin 3 → Fin 1
s₄₅ₗ1610 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1611: 路径 (12, 8, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1611 : Fin 3 → Fin 1
s₄₅ₗ1611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1612: 路径 (12, 8, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1612 : Fin 1 → Fin 1
s₄₅ₗ1612 = (λ { fzero → fzero })

--   叶 1613: 路径 (12, 8, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1613 : Fin 1 → Fin 1
s₄₅ₗ1613 = (λ { fzero → fzero })

--   叶 1614: 路径 (12, 8, 7, 6, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1614 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1614 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1614 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1614 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1614 fzero fzero = refl
orth₄₅ₗ1614 fzero (fsuc fzero) = refl
orth₄₅ₗ1614 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1614 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1614 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1614 = line-bound≡ B₄₅ A₄₅ₗ1614 9 refl

--   叶 1615: 路径 (12, 8, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1615 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1615 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1615 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1615 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1615 fzero fzero = refl
orth₄₅ₗ1615 fzero (fsuc fzero) = refl
orth₄₅ₗ1615 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1615 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1615 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1615 = line-bound≡ B₄₅ A₄₅ₗ1615 9 refl

--   叶 1616: 路径 (12, 8, 7, 6, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1616 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1616 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1616 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1616 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1616 fzero fzero = refl
orth₄₅ₗ1616 fzero (fsuc fzero) = refl
orth₄₅ₗ1616 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1616 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1616 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1616 = line-bound≡ B₄₅ A₄₅ₗ1616 9 refl

--   叶 1617: 路径 (12, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1617 : Fin 2 → Fin 1
s₄₅ₗ1617 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1618: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1618 : Fin 2 → Fin 1
s₄₅ₗ1618 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1619: 路径 (12, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1619 : Fin 3 → Fin 1
s₄₅ₗ1619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1620: 路径 (12, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1620 : Fin 3 → Fin 1
s₄₅ₗ1620 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1621: 路径 (12, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1621 : Fin 3 → Fin 1
s₄₅ₗ1621 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1622: 路径 (12, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1622 : Fin 3 → Fin 1
s₄₅ₗ1622 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1623: 路径 (12, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1623 : Fin 1 → Fin 1
s₄₅ₗ1623 = (λ { fzero → fzero })

--   叶 1624: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1624 : Fin 1 → Fin 1
s₄₅ₗ1624 = (λ { fzero → fzero })

--   叶 1625: 路径 (12, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1625 : Fin 3 → Fin 1
s₄₅ₗ1625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1626: 路径 (12, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1626 : Fin 3 → Fin 1
s₄₅ₗ1626 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1627: 路径 (12, 9, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1627 : Fin 3 → Fin 1
s₄₅ₗ1627 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1628: 路径 (12, 9, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1628 : Fin 3 → Fin 1
s₄₅ₗ1628 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1629: 路径 (12, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1629 : Fin 1 → Fin 1
s₄₅ₗ1629 = (λ { fzero → fzero })

--   叶 1630: 路径 (12, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1630 : Fin 1 → Fin 1
s₄₅ₗ1630 = (λ { fzero → fzero })

--   叶 1631: 路径 (12, 9, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1631 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1631 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1631 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1631 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1631 fzero fzero = refl
orth₄₅ₗ1631 fzero (fsuc fzero) = refl
orth₄₅ₗ1631 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1631 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1631 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1631 = line-bound≡ B₄₅ A₄₅ₗ1631 9 refl

--   叶 1632: 路径 (12, 9, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1632 : Fin 3 → Fin 1
s₄₅ₗ1632 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1633: 路径 (12, 9, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1633 : Fin 3 → Fin 1
s₄₅ₗ1633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1634: 路径 (12, 9, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1634 : Fin 3 → Fin 1
s₄₅ₗ1634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1635: 路径 (12, 9, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1635 : Fin 3 → Fin 1
s₄₅ₗ1635 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1636: 路径 (12, 9, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1636 : Fin 1 → Fin 1
s₄₅ₗ1636 = (λ { fzero → fzero })

--   叶 1637: 路径 (12, 9, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1637 : Fin 1 → Fin 1
s₄₅ₗ1637 = (λ { fzero → fzero })

--   叶 1638: 路径 (12, 9, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1638 : Fin 3 → Fin 1
s₄₅ₗ1638 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1639: 路径 (12, 9, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1639 : Fin 3 → Fin 1
s₄₅ₗ1639 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1640: 路径 (12, 9, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1640 : Fin 3 → Fin 1
s₄₅ₗ1640 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1641: 路径 (12, 9, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1641 : Fin 3 → Fin 1
s₄₅ₗ1641 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1642: 路径 (12, 9, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1642 : Fin 1 → Fin 1
s₄₅ₗ1642 = (λ { fzero → fzero })

--   叶 1643: 路径 (12, 9, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1643 : Fin 1 → Fin 1
s₄₅ₗ1643 = (λ { fzero → fzero })

--   叶 1644: 路径 (12, 9, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1644 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1644 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1644 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1644 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1644 fzero fzero = refl
orth₄₅ₗ1644 fzero (fsuc fzero) = refl
orth₄₅ₗ1644 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1644 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1644 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1644 = line-bound≡ B₄₅ A₄₅ₗ1644 9 refl

--   叶 1645: 路径 (12, 9, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1645 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1645 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1645 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1645 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1645 fzero fzero = refl
orth₄₅ₗ1645 fzero (fsuc fzero) = refl
orth₄₅ₗ1645 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1645 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1645 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1645 = line-bound≡ B₄₅ A₄₅ₗ1645 9 refl

--   叶 1646: 路径 (12, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1646 : Fin 3 → Fin 1
s₄₅ₗ1646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1647: 路径 (12, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1647 : Fin 3 → Fin 1
s₄₅ₗ1647 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1648: 路径 (12, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1648 : Fin 3 → Fin 1
s₄₅ₗ1648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1649: 路径 (12, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1649 : Fin 3 → Fin 1
s₄₅ₗ1649 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1650: 路径 (12, 9, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1650 : Fin 1 → Fin 1
s₄₅ₗ1650 = (λ { fzero → fzero })

--   叶 1651: 路径 (12, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1651 : Fin 1 → Fin 1
s₄₅ₗ1651 = (λ { fzero → fzero })

--   叶 1652: 路径 (12, 9, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1652 : Fin 3 → Fin 1
s₄₅ₗ1652 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1653: 路径 (12, 9, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1653 : Fin 3 → Fin 1
s₄₅ₗ1653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1654: 路径 (12, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1654 : Fin 3 → Fin 1
s₄₅ₗ1654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1655: 路径 (12, 9, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1655 : Fin 3 → Fin 1
s₄₅ₗ1655 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1656: 路径 (12, 9, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1656 : Fin 1 → Fin 1
s₄₅ₗ1656 = (λ { fzero → fzero })

--   叶 1657: 路径 (12, 9, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1657 : Fin 1 → Fin 1
s₄₅ₗ1657 = (λ { fzero → fzero })

--   叶 1658: 路径 (12, 9, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1658 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1658 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1658 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1658 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1658 fzero fzero = refl
orth₄₅ₗ1658 fzero (fsuc fzero) = refl
orth₄₅ₗ1658 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1658 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1658 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1658 = line-bound≡ B₄₅ A₄₅ₗ1658 9 refl

--   叶 1659: 路径 (12, 9, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1659 : Fin 3 → Fin 1
s₄₅ₗ1659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1660: 路径 (12, 9, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1660 : Fin 3 → Fin 1
s₄₅ₗ1660 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1661: 路径 (12, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1661 : Fin 3 → Fin 1
s₄₅ₗ1661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1662: 路径 (12, 9, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1662 : Fin 3 → Fin 1
s₄₅ₗ1662 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1663: 路径 (12, 9, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1663 : Fin 1 → Fin 1
s₄₅ₗ1663 = (λ { fzero → fzero })

--   叶 1664: 路径 (12, 9, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1664 : Fin 1 → Fin 1
s₄₅ₗ1664 = (λ { fzero → fzero })

--   叶 1665: 路径 (12, 9, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1665 : Fin 3 → Fin 1
s₄₅ₗ1665 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1666: 路径 (12, 9, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1666 : Fin 3 → Fin 1
s₄₅ₗ1666 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1667: 路径 (12, 9, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1667 : Fin 3 → Fin 1
s₄₅ₗ1667 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1668: 路径 (12, 9, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1668 : Fin 3 → Fin 1
s₄₅ₗ1668 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1669: 路径 (12, 9, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1669 : Fin 1 → Fin 1
s₄₅ₗ1669 = (λ { fzero → fzero })

--   叶 1670: 路径 (12, 9, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1670 : Fin 1 → Fin 1
s₄₅ₗ1670 = (λ { fzero → fzero })

--   叶 1671: 路径 (12, 9, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1671 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1671 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1671 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1671 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1671 fzero fzero = refl
orth₄₅ₗ1671 fzero (fsuc fzero) = refl
orth₄₅ₗ1671 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1671 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1671 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1671 = line-bound≡ B₄₅ A₄₅ₗ1671 9 refl

--   叶 1672: 路径 (12, 9, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1672 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1672 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1672 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1672 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1672 fzero fzero = refl
orth₄₅ₗ1672 fzero (fsuc fzero) = refl
orth₄₅ₗ1672 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1672 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1672 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1672 = line-bound≡ B₄₅ A₄₅ₗ1672 9 refl

--   叶 1673: 路径 (12, 9, 6, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1673 : Fin 3 → Fin 1
s₄₅ₗ1673 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1674: 路径 (12, 9, 6, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1674 : Fin 3 → Fin 1
s₄₅ₗ1674 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1675: 路径 (12, 9, 6, 6, 1, 1), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1675 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1675 fzero = vec₃ T₀ T₁ T₁
M₄₅ₗ1675 : Fin 6 → Fin 6
M₄₅ₗ1675 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ1675 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ1675 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ1675 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₄₅ₗ1675 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1675 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1675 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1675 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1675 q)) k)) ≡ T₀
orth₄₅ₗ1675 fzero fzero = refl
orth₄₅ₗ1675 fzero (fsuc fzero) = refl
orth₄₅ₗ1675 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1675 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1675 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1675 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1675-inj : ∀ q q′ → M₄₅ₗ1675 q ≡ M₄₅ₗ1675 q′ → q ≡ q′
M₄₅ₗ1675-inj fzero fzero refl = refl
M₄₅ₗ1675-inj fzero (fsuc fzero) ()
M₄₅ₗ1675-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1675-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1675-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1675-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1675-inj (fsuc fzero) fzero ()
M₄₅ₗ1675-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1675-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1675-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1675-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1675-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1675-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1675-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1675-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1675-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1675-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1675-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1675-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1675 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1675 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1675 = line-bound≡ B₄₅ A₄₅ₗ1675 6 refl

--   叶 1676: 路径 (12, 9, 6, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1676 : Fin 1 → Fin 1
s₄₅ₗ1676 = (λ { fzero → fzero })

--   叶 1677: 路径 (12, 9, 6, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1677 : Fin 1 → Fin 1
s₄₅ₗ1677 = (λ { fzero → fzero })

--   叶 1678: 路径 (12, 9, 6, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1678 : Fin 3 → Fin 1
s₄₅ₗ1678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1679: 路径 (12, 9, 6, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1679 : Fin 3 → Fin 1
s₄₅ₗ1679 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1680: 路径 (12, 9, 6, 6, 4, 1, 1), 选格 [0, 1, 2, 3, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1680 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1680 fzero = vec₃ T₀ T₁ T₁
M₄₅ₗ1680 : Fin 6 → Fin 7
M₄₅ₗ1680 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ1680 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ1680 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ1680 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ1680 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1680 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1680 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1680 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1680 q)) k)) ≡ T₀
orth₄₅ₗ1680 fzero fzero = refl
orth₄₅ₗ1680 fzero (fsuc fzero) = refl
orth₄₅ₗ1680 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1680 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1680 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1680 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1680-inj : ∀ q q′ → M₄₅ₗ1680 q ≡ M₄₅ₗ1680 q′ → q ≡ q′
M₄₅ₗ1680-inj fzero fzero refl = refl
M₄₅ₗ1680-inj fzero (fsuc fzero) ()
M₄₅ₗ1680-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1680-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1680-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1680-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1680-inj (fsuc fzero) fzero ()
M₄₅ₗ1680-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1680-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1680-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1680-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1680-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1680-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1680-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1680-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1680-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1680-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1680-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1680-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1680 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1680 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1680 = line-bound≡ B₄₅ A₄₅ₗ1680 6 refl

--   叶 1681: 路径 (12, 9, 6, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1681 : Fin 1 → Fin 1
s₄₅ₗ1681 = (λ { fzero → fzero })

--   叶 1682: 路径 (12, 9, 6, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1682 : Fin 1 → Fin 1
s₄₅ₗ1682 = (λ { fzero → fzero })

--   叶 1683: 路径 (12, 9, 6, 6, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1683 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1683 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1683 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1683 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1683 fzero fzero = refl
orth₄₅ₗ1683 fzero (fsuc fzero) = refl
orth₄₅ₗ1683 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1683 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1683 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1683 = line-bound≡ B₄₅ A₄₅ₗ1683 9 refl

--   叶 1684: 路径 (12, 9, 6, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1684 : Fin 3 → Fin 1
s₄₅ₗ1684 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1685: 路径 (12, 9, 6, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1685 : Fin 3 → Fin 1
s₄₅ₗ1685 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1686: 路径 (12, 9, 6, 6, 5, 1, 1), 选格 [0, 1, 2, 3, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1686 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1686 fzero = vec₃ T₀ T₁ T₁
M₄₅ₗ1686 : Fin 6 → Fin 7
M₄₅ₗ1686 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ1686 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ1686 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ1686 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ1686 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1686 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1686 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1686 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1686 q)) k)) ≡ T₀
orth₄₅ₗ1686 fzero fzero = refl
orth₄₅ₗ1686 fzero (fsuc fzero) = refl
orth₄₅ₗ1686 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1686 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1686 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1686 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1686-inj : ∀ q q′ → M₄₅ₗ1686 q ≡ M₄₅ₗ1686 q′ → q ≡ q′
M₄₅ₗ1686-inj fzero fzero refl = refl
M₄₅ₗ1686-inj fzero (fsuc fzero) ()
M₄₅ₗ1686-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1686-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1686-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1686-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1686-inj (fsuc fzero) fzero ()
M₄₅ₗ1686-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1686-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1686-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1686-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1686-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1686-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1686-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1686-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1686-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1686-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1686-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1686-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1686 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1686 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1686 = line-bound≡ B₄₅ A₄₅ₗ1686 6 refl

--   叶 1687: 路径 (12, 9, 6, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1687 : Fin 1 → Fin 1
s₄₅ₗ1687 = (λ { fzero → fzero })

--   叶 1688: 路径 (12, 9, 6, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1688 : Fin 1 → Fin 1
s₄₅ₗ1688 = (λ { fzero → fzero })

--   叶 1689: 路径 (12, 9, 6, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1689 : Fin 3 → Fin 1
s₄₅ₗ1689 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1690: 路径 (12, 9, 6, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1690 : Fin 3 → Fin 1
s₄₅ₗ1690 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1691: 路径 (12, 9, 6, 6, 5, 4, 1, 1), 选格 [0, 1, 2, 3, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1691 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1691 fzero = vec₃ T₀ T₁ T₁
M₄₅ₗ1691 : Fin 6 → Fin 8
M₄₅ₗ1691 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
M₄₅ₗ1691 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ1691 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ1691 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ1691 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1691 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1691 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1691 c k) ⊗ (ω₄₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1691 q)) k)) ≡ T₀
orth₄₅ₗ1691 fzero fzero = refl
orth₄₅ₗ1691 fzero (fsuc fzero) = refl
orth₄₅ₗ1691 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1691 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1691 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1691 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1691-inj : ∀ q q′ → M₄₅ₗ1691 q ≡ M₄₅ₗ1691 q′ → q ≡ q′
M₄₅ₗ1691-inj fzero fzero refl = refl
M₄₅ₗ1691-inj fzero (fsuc fzero) ()
M₄₅ₗ1691-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1691-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1691-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1691-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1691-inj (fsuc fzero) fzero ()
M₄₅ₗ1691-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1691-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1691-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1691-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1691-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1691-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1691-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1691-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1691-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1691-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1691-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1691-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1691 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1691 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1691 = line-bound≡ B₄₅ A₄₅ₗ1691 6 refl

--   叶 1692: 路径 (12, 9, 6, 6, 5, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1692 : Fin 1 → Fin 1
s₄₅ₗ1692 = (λ { fzero → fzero })

--   叶 1693: 路径 (12, 9, 6, 6, 5, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1693 : Fin 1 → Fin 1
s₄₅ₗ1693 = (λ { fzero → fzero })

--   叶 1694: 路径 (12, 9, 6, 6, 5, 4, 4), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1694 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1694 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1694 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1694 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1694 fzero fzero = refl
orth₄₅ₗ1694 fzero (fsuc fzero) = refl
orth₄₅ₗ1694 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1694 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1694 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1694 = line-bound≡ B₄₅ A₄₅ₗ1694 9 refl

--   叶 1695: 路径 (12, 9, 6, 6, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1695 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1695 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1695 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1695 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1695 fzero fzero = refl
orth₄₅ₗ1695 fzero (fsuc fzero) = refl
orth₄₅ₗ1695 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1695 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1695 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1695 = line-bound≡ B₄₅ A₄₅ₗ1695 9 refl

--   叶 1696: 路径 (12, 9, 6, 6, 6), 选格 [2, 3, 4], 平面, 块 6; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1696 : Fin 3 → Fin 1
s₄₅ₗ1696 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1697: 路径 (12, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1697 : Fin 3 → Fin 1
s₄₅ₗ1697 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1698: 路径 (12, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1698 : Fin 3 → Fin 1
s₄₅ₗ1698 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1699: 路径 (12, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1699 : Fin 3 → Fin 1
s₄₅ₗ1699 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1700: 路径 (12, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1700 : Fin 3 → Fin 1
s₄₅ₗ1700 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1701: 路径 (12, 9, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1701 : Fin 1 → Fin 1
s₄₅ₗ1701 = (λ { fzero → fzero })

--   叶 1702: 路径 (12, 9, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1702 : Fin 1 → Fin 1
s₄₅ₗ1702 = (λ { fzero → fzero })

--   叶 1703: 路径 (12, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1703 : Fin 3 → Fin 1
s₄₅ₗ1703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1704: 路径 (12, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1704 : Fin 3 → Fin 1
s₄₅ₗ1704 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1705: 路径 (12, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1705 : Fin 3 → Fin 1
s₄₅ₗ1705 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1706: 路径 (12, 9, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1706 : Fin 3 → Fin 1
s₄₅ₗ1706 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1707: 路径 (12, 9, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1707 : Fin 1 → Fin 1
s₄₅ₗ1707 = (λ { fzero → fzero })

--   叶 1708: 路径 (12, 9, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1708 : Fin 1 → Fin 1
s₄₅ₗ1708 = (λ { fzero → fzero })

--   叶 1709: 路径 (12, 9, 7, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1709 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1709 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1709 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1709 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1709 fzero fzero = refl
orth₄₅ₗ1709 fzero (fsuc fzero) = refl
orth₄₅ₗ1709 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1709 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1709 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1709 = line-bound≡ B₄₅ A₄₅ₗ1709 9 refl

--   叶 1710: 路径 (12, 9, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1710 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1710 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1710 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1710 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1710 fzero fzero = refl
orth₄₅ₗ1710 fzero (fsuc fzero) = refl
orth₄₅ₗ1710 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1710 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1710 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1710 = line-bound≡ B₄₅ A₄₅ₗ1710 9 refl

--   叶 1711: 路径 (12, 9, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1711 : Fin 3 → Fin 1
s₄₅ₗ1711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1712: 路径 (12, 9, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1712 : Fin 3 → Fin 1
s₄₅ₗ1712 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1713: 路径 (12, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1713 : Fin 3 → Fin 1
s₄₅ₗ1713 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1714: 路径 (12, 9, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1714 : Fin 3 → Fin 1
s₄₅ₗ1714 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1715: 路径 (12, 9, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1715 : Fin 1 → Fin 1
s₄₅ₗ1715 = (λ { fzero → fzero })

--   叶 1716: 路径 (12, 9, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1716 : Fin 1 → Fin 1
s₄₅ₗ1716 = (λ { fzero → fzero })

--   叶 1717: 路径 (12, 9, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1717 : Fin 3 → Fin 1
s₄₅ₗ1717 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1718: 路径 (12, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1718 : Fin 3 → Fin 1
s₄₅ₗ1718 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1719: 路径 (12, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1719 : Fin 3 → Fin 1
s₄₅ₗ1719 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1720: 路径 (12, 9, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1720 : Fin 3 → Fin 1
s₄₅ₗ1720 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1721: 路径 (12, 9, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1721 : Fin 1 → Fin 1
s₄₅ₗ1721 = (λ { fzero → fzero })

--   叶 1722: 路径 (12, 9, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1722 : Fin 1 → Fin 1
s₄₅ₗ1722 = (λ { fzero → fzero })

--   叶 1723: 路径 (12, 9, 7, 6, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1723 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1723 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1723 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1723 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1723 fzero fzero = refl
orth₄₅ₗ1723 fzero (fsuc fzero) = refl
orth₄₅ₗ1723 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1723 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1723 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1723 = line-bound≡ B₄₅ A₄₅ₗ1723 9 refl

--   叶 1724: 路径 (12, 9, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1724 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1724 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1724 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1724 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1724 fzero fzero = refl
orth₄₅ₗ1724 fzero (fsuc fzero) = refl
orth₄₅ₗ1724 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1724 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1724 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1724 = line-bound≡ B₄₅ A₄₅ₗ1724 9 refl

--   叶 1725: 路径 (12, 9, 7, 6, 6), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1725 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1725 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1725 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1725 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1725 fzero fzero = refl
orth₄₅ₗ1725 fzero (fsuc fzero) = refl
orth₄₅ₗ1725 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1725 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1725 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1725 = line-bound≡ B₄₅ A₄₅ₗ1725 9 refl

--   叶 1726: 路径 (12, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1726 : Fin 2 → Fin 1
s₄₅ₗ1726 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1727: 路径 (12, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1727 : Fin 3 → Fin 1
s₄₅ₗ1727 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1728: 路径 (12, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1728 : Fin 3 → Fin 1
s₄₅ₗ1728 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1729: 路径 (12, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1729 : Fin 3 → Fin 1
s₄₅ₗ1729 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1730: 路径 (12, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1730 : Fin 3 → Fin 1
s₄₅ₗ1730 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1731: 路径 (12, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1731 : Fin 1 → Fin 1
s₄₅ₗ1731 = (λ { fzero → fzero })

--   叶 1732: 路径 (12, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1732 : Fin 1 → Fin 1
s₄₅ₗ1732 = (λ { fzero → fzero })

--   叶 1733: 路径 (12, 9, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1733 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1733 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1733 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1733 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1733 fzero fzero = refl
orth₄₅ₗ1733 fzero (fsuc fzero) = refl
orth₄₅ₗ1733 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1733 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1733 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1733 = line-bound≡ B₄₅ A₄₅ₗ1733 9 refl

--   叶 1734: 路径 (12, 9, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1734 : Fin 3 → Fin 1
s₄₅ₗ1734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1735: 路径 (12, 9, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1735 : Fin 3 → Fin 1
s₄₅ₗ1735 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1736: 路径 (12, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1736 : Fin 3 → Fin 1
s₄₅ₗ1736 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1737: 路径 (12, 9, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1737 : Fin 3 → Fin 1
s₄₅ₗ1737 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1738: 路径 (12, 9, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1738 : Fin 1 → Fin 1
s₄₅ₗ1738 = (λ { fzero → fzero })

--   叶 1739: 路径 (12, 9, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1739 : Fin 1 → Fin 1
s₄₅ₗ1739 = (λ { fzero → fzero })

--   叶 1740: 路径 (12, 9, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1740 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1740 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1740 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1740 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1740 fzero fzero = refl
orth₄₅ₗ1740 fzero (fsuc fzero) = refl
orth₄₅ₗ1740 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1740 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1740 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1740 = line-bound≡ B₄₅ A₄₅ₗ1740 9 refl

--   叶 1741: 路径 (12, 9, 8, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1741 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1741 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1741 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1741 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1741 fzero fzero = refl
orth₄₅ₗ1741 fzero (fsuc fzero) = refl
orth₄₅ₗ1741 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1741 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1741 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1741 = line-bound≡ B₄₅ A₄₅ₗ1741 9 refl

--   叶 1742: 路径 (12, 9, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1742 : Fin 3 → Fin 1
s₄₅ₗ1742 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1743: 路径 (12, 9, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1743 : Fin 3 → Fin 1
s₄₅ₗ1743 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1744: 路径 (12, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1744 : Fin 3 → Fin 1
s₄₅ₗ1744 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1745: 路径 (12, 9, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1745 : Fin 3 → Fin 1
s₄₅ₗ1745 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1746: 路径 (12, 9, 8, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1746 : Fin 1 → Fin 1
s₄₅ₗ1746 = (λ { fzero → fzero })

--   叶 1747: 路径 (12, 9, 8, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1747 : Fin 1 → Fin 1
s₄₅ₗ1747 = (λ { fzero → fzero })

--   叶 1748: 路径 (12, 9, 8, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1748 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1748 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1748 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1748 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1748 fzero fzero = refl
orth₄₅ₗ1748 fzero (fsuc fzero) = refl
orth₄₅ₗ1748 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1748 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1748 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1748 = line-bound≡ B₄₅ A₄₅ₗ1748 9 refl

--   叶 1749: 路径 (12, 9, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1749 : Fin 3 → Fin 1
s₄₅ₗ1749 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1750: 路径 (12, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1750 : Fin 3 → Fin 1
s₄₅ₗ1750 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1751: 路径 (12, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1751 : Fin 3 → Fin 1
s₄₅ₗ1751 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1752: 路径 (12, 9, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1752 : Fin 3 → Fin 1
s₄₅ₗ1752 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1753: 路径 (12, 9, 8, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1753 : Fin 1 → Fin 1
s₄₅ₗ1753 = (λ { fzero → fzero })

--   叶 1754: 路径 (12, 9, 8, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1754 : Fin 1 → Fin 1
s₄₅ₗ1754 = (λ { fzero → fzero })

--   叶 1755: 路径 (12, 9, 8, 6, 5, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1755 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1755 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1755 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1755 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1755 fzero fzero = refl
orth₄₅ₗ1755 fzero (fsuc fzero) = refl
orth₄₅ₗ1755 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1755 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1755 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1755 = line-bound≡ B₄₅ A₄₅ₗ1755 9 refl

--   叶 1756: 路径 (12, 9, 8, 6, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1756 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1756 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1756 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1756 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1756 fzero fzero = refl
orth₄₅ₗ1756 fzero (fsuc fzero) = refl
orth₄₅ₗ1756 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1756 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1756 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1756 = line-bound≡ B₄₅ A₄₅ₗ1756 9 refl

--   叶 1757: 路径 (12, 9, 8, 6, 6), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1757 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1757 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1757 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1757 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1757 fzero fzero = refl
orth₄₅ₗ1757 fzero (fsuc fzero) = refl
orth₄₅ₗ1757 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1757 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1757 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1757 = line-bound≡ B₄₅ A₄₅ₗ1757 9 refl

--   叶 1758: 路径 (12, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1758 : Fin 3 → Fin 1
s₄₅ₗ1758 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1759: 路径 (12, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1759 : Fin 3 → Fin 1
s₄₅ₗ1759 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1760: 路径 (12, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1760 : Fin 3 → Fin 1
s₄₅ₗ1760 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1761: 路径 (12, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1761 : Fin 3 → Fin 1
s₄₅ₗ1761 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1762: 路径 (12, 9, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1762 : Fin 1 → Fin 1
s₄₅ₗ1762 = (λ { fzero → fzero })

--   叶 1763: 路径 (12, 9, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1763 : Fin 1 → Fin 1
s₄₅ₗ1763 = (λ { fzero → fzero })

--   叶 1764: 路径 (12, 9, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1764 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1764 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1764 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1764 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1764 fzero fzero = refl
orth₄₅ₗ1764 fzero (fsuc fzero) = refl
orth₄₅ₗ1764 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1764 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1764 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1764 = line-bound≡ B₄₅ A₄₅ₗ1764 9 refl

--   叶 1765: 路径 (12, 9, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1765 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1765 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1765 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1765 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1765 fzero fzero = refl
orth₄₅ₗ1765 fzero (fsuc fzero) = refl
orth₄₅ₗ1765 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1765 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1765 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1765 = line-bound≡ B₄₅ A₄₅ₗ1765 9 refl

--   叶 1766: 路径 (12, 9, 8, 7, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1766 : Fin 3 → Fin 1
s₄₅ₗ1766 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1767: 路径 (12, 9, 8, 7, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1767 : Fin 3 → Fin 1
s₄₅ₗ1767 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1768: 路径 (12, 9, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1768 : Fin 3 → Fin 1
s₄₅ₗ1768 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1769: 路径 (12, 9, 8, 7, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1769 : Fin 3 → Fin 1
s₄₅ₗ1769 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1770: 路径 (12, 9, 8, 7, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1770 : Fin 1 → Fin 1
s₄₅ₗ1770 = (λ { fzero → fzero })

--   叶 1771: 路径 (12, 9, 8, 7, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1771 : Fin 1 → Fin 1
s₄₅ₗ1771 = (λ { fzero → fzero })

--   叶 1772: 路径 (12, 9, 8, 7, 6, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1772 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1772 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1772 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1772 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1772 fzero fzero = refl
orth₄₅ₗ1772 fzero (fsuc fzero) = refl
orth₄₅ₗ1772 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1772 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1772 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1772 = line-bound≡ B₄₅ A₄₅ₗ1772 9 refl

--   叶 1773: 路径 (12, 9, 8, 7, 6, 5), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1773 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1773 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1773 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1773 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1773 fzero fzero = refl
orth₄₅ₗ1773 fzero (fsuc fzero) = refl
orth₄₅ₗ1773 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1773 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1773 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1773 = line-bound≡ B₄₅ A₄₅ₗ1773 9 refl

--   叶 1774: 路径 (12, 9, 8, 7, 6, 6), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1774 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1774 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1774 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1774 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1774 fzero fzero = refl
orth₄₅ₗ1774 fzero (fsuc fzero) = refl
orth₄₅ₗ1774 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1774 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1774 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1774 = line-bound≡ B₄₅ A₄₅ₗ1774 9 refl

--   叶 1775: 路径 (12, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1775 : Fin 2 → Fin 1
s₄₅ₗ1775 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1776: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1776 : Fin 2 → Fin 1
s₄₅ₗ1776 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1777: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1777 : Fin 2 → Fin 1
s₄₅ₗ1777 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1778: 路径 (12, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1778 : Fin 3 → Fin 1
s₄₅ₗ1778 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1779: 路径 (12, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1779 : Fin 3 → Fin 1
s₄₅ₗ1779 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1780: 路径 (12, 10, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1780 : Fin 3 → Fin 1
s₄₅ₗ1780 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1781: 路径 (12, 10, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1781 : Fin 3 → Fin 1
s₄₅ₗ1781 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1782: 路径 (12, 10, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1782 : Fin 1 → Fin 1
s₄₅ₗ1782 = (λ { fzero → fzero })

--   叶 1783: 路径 (12, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1783 : Fin 1 → Fin 1
s₄₅ₗ1783 = (λ { fzero → fzero })

--   叶 1784: 路径 (12, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1784 : Fin 3 → Fin 1
s₄₅ₗ1784 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1785: 路径 (12, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1785 : Fin 3 → Fin 1
s₄₅ₗ1785 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1786: 路径 (12, 10, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1786 : Fin 3 → Fin 1
s₄₅ₗ1786 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1787: 路径 (12, 10, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1787 : Fin 3 → Fin 1
s₄₅ₗ1787 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1788: 路径 (12, 10, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1788 : Fin 1 → Fin 1
s₄₅ₗ1788 = (λ { fzero → fzero })

--   叶 1789: 路径 (12, 10, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1789 : Fin 1 → Fin 1
s₄₅ₗ1789 = (λ { fzero → fzero })

--   叶 1790: 路径 (12, 10, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1790 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1790 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1790 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1790 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1790 fzero fzero = refl
orth₄₅ₗ1790 fzero (fsuc fzero) = refl
orth₄₅ₗ1790 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1790 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1790 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1790 = line-bound≡ B₄₅ A₄₅ₗ1790 9 refl

--   叶 1791: 路径 (12, 10, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1791 : Fin 3 → Fin 1
s₄₅ₗ1791 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1792: 路径 (12, 10, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1792 : Fin 3 → Fin 1
s₄₅ₗ1792 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1793: 路径 (12, 10, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1793 : Fin 3 → Fin 1
s₄₅ₗ1793 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1794: 路径 (12, 10, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1794 : Fin 3 → Fin 1
s₄₅ₗ1794 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1795: 路径 (12, 10, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1795 : Fin 1 → Fin 1
s₄₅ₗ1795 = (λ { fzero → fzero })

--   叶 1796: 路径 (12, 10, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1796 : Fin 1 → Fin 1
s₄₅ₗ1796 = (λ { fzero → fzero })

--   叶 1797: 路径 (12, 10, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1797 : Fin 3 → Fin 1
s₄₅ₗ1797 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1798: 路径 (12, 10, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1798 : Fin 3 → Fin 1
s₄₅ₗ1798 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1799: 路径 (12, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1799 : Fin 3 → Fin 1
s₄₅ₗ1799 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1800: 路径 (12, 10, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1800 : Fin 3 → Fin 1
s₄₅ₗ1800 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1801: 路径 (12, 10, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1801 : Fin 1 → Fin 1
s₄₅ₗ1801 = (λ { fzero → fzero })

--   叶 1802: 路径 (12, 10, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1802 : Fin 1 → Fin 1
s₄₅ₗ1802 = (λ { fzero → fzero })

--   叶 1803: 路径 (12, 10, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1803 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1803 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1803 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1803 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1803 fzero fzero = refl
orth₄₅ₗ1803 fzero (fsuc fzero) = refl
orth₄₅ₗ1803 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1803 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1803 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1803 = line-bound≡ B₄₅ A₄₅ₗ1803 9 refl

--   叶 1804: 路径 (12, 10, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1804 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1804 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1804 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1804 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1804 fzero fzero = refl
orth₄₅ₗ1804 fzero (fsuc fzero) = refl
orth₄₅ₗ1804 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1804 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1804 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1804 = line-bound≡ B₄₅ A₄₅ₗ1804 9 refl

--   叶 1805: 路径 (12, 10, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1805 : Fin 3 → Fin 1
s₄₅ₗ1805 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1806: 路径 (12, 10, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1806 : Fin 3 → Fin 1
s₄₅ₗ1806 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1807: 路径 (12, 10, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1807 : Fin 3 → Fin 1
s₄₅ₗ1807 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1808: 路径 (12, 10, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1808 : Fin 3 → Fin 1
s₄₅ₗ1808 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1809: 路径 (12, 10, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1809 : Fin 1 → Fin 1
s₄₅ₗ1809 = (λ { fzero → fzero })

--   叶 1810: 路径 (12, 10, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1810 : Fin 1 → Fin 1
s₄₅ₗ1810 = (λ { fzero → fzero })

--   叶 1811: 路径 (12, 10, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1811 : Fin 3 → Fin 1
s₄₅ₗ1811 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1812: 路径 (12, 10, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1812 : Fin 3 → Fin 1
s₄₅ₗ1812 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1813: 路径 (12, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1813 : Fin 3 → Fin 1
s₄₅ₗ1813 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1814: 路径 (12, 10, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1814 : Fin 3 → Fin 1
s₄₅ₗ1814 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1815: 路径 (12, 10, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1815 : Fin 1 → Fin 1
s₄₅ₗ1815 = (λ { fzero → fzero })

--   叶 1816: 路径 (12, 10, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1816 : Fin 1 → Fin 1
s₄₅ₗ1816 = (λ { fzero → fzero })

--   叶 1817: 路径 (12, 10, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1817 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1817 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1817 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1817 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1817 fzero fzero = refl
orth₄₅ₗ1817 fzero (fsuc fzero) = refl
orth₄₅ₗ1817 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1817 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1817 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1817 = line-bound≡ B₄₅ A₄₅ₗ1817 9 refl

--   叶 1818: 路径 (12, 10, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1818 : Fin 3 → Fin 1
s₄₅ₗ1818 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1819: 路径 (12, 10, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1819 : Fin 3 → Fin 1
s₄₅ₗ1819 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1820: 路径 (12, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1820 : Fin 3 → Fin 1
s₄₅ₗ1820 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1821: 路径 (12, 10, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1821 : Fin 3 → Fin 1
s₄₅ₗ1821 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1822: 路径 (12, 10, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1822 : Fin 1 → Fin 1
s₄₅ₗ1822 = (λ { fzero → fzero })

--   叶 1823: 路径 (12, 10, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1823 : Fin 1 → Fin 1
s₄₅ₗ1823 = (λ { fzero → fzero })

--   叶 1824: 路径 (12, 10, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1824 : Fin 3 → Fin 1
s₄₅ₗ1824 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1825: 路径 (12, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1825 : Fin 3 → Fin 1
s₄₅ₗ1825 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1826: 路径 (12, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1826 : Fin 3 → Fin 1
s₄₅ₗ1826 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1827: 路径 (12, 10, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1827 : Fin 3 → Fin 1
s₄₅ₗ1827 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1828: 路径 (12, 10, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1828 : Fin 1 → Fin 1
s₄₅ₗ1828 = (λ { fzero → fzero })

--   叶 1829: 路径 (12, 10, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1829 : Fin 1 → Fin 1
s₄₅ₗ1829 = (λ { fzero → fzero })

--   叶 1830: 路径 (12, 10, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1830 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1830 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1830 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1830 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1830 fzero fzero = refl
orth₄₅ₗ1830 fzero (fsuc fzero) = refl
orth₄₅ₗ1830 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1830 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1830 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1830 = line-bound≡ B₄₅ A₄₅ₗ1830 9 refl

--   叶 1831: 路径 (12, 10, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1831 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1831 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1831 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1831 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1831 fzero fzero = refl
orth₄₅ₗ1831 fzero (fsuc fzero) = refl
orth₄₅ₗ1831 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1831 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1831 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1831 = line-bound≡ B₄₅ A₄₅ₗ1831 9 refl

--   叶 1832: 路径 (12, 10, 6, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1832 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1832 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1832 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1832 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1832 fzero fzero = refl
orth₄₅ₗ1832 fzero (fsuc fzero) = refl
orth₄₅ₗ1832 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1832 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1832 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1832 = line-bound≡ B₄₅ A₄₅ₗ1832 9 refl

--   叶 1833: 路径 (12, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1833 : Fin 3 → Fin 1
s₄₅ₗ1833 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1834: 路径 (12, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1834 : Fin 3 → Fin 1
s₄₅ₗ1834 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1835: 路径 (12, 10, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1835 : Fin 3 → Fin 1
s₄₅ₗ1835 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1836: 路径 (12, 10, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1836 : Fin 3 → Fin 1
s₄₅ₗ1836 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1837: 路径 (12, 10, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1837 : Fin 1 → Fin 1
s₄₅ₗ1837 = (λ { fzero → fzero })

--   叶 1838: 路径 (12, 10, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1838 : Fin 1 → Fin 1
s₄₅ₗ1838 = (λ { fzero → fzero })

--   叶 1839: 路径 (12, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1839 : Fin 3 → Fin 1
s₄₅ₗ1839 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1840: 路径 (12, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1840 : Fin 3 → Fin 1
s₄₅ₗ1840 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1841: 路径 (12, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1841 : Fin 3 → Fin 1
s₄₅ₗ1841 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1842: 路径 (12, 10, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1842 : Fin 3 → Fin 1
s₄₅ₗ1842 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1843: 路径 (12, 10, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1843 : Fin 1 → Fin 1
s₄₅ₗ1843 = (λ { fzero → fzero })

--   叶 1844: 路径 (12, 10, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1844 : Fin 1 → Fin 1
s₄₅ₗ1844 = (λ { fzero → fzero })

--   叶 1845: 路径 (12, 10, 7, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1845 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1845 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1845 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1845 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1845 fzero fzero = refl
orth₄₅ₗ1845 fzero (fsuc fzero) = refl
orth₄₅ₗ1845 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1845 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1845 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1845 = line-bound≡ B₄₅ A₄₅ₗ1845 9 refl

--   叶 1846: 路径 (12, 10, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1846 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1846 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1846 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1846 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1846 fzero fzero = refl
orth₄₅ₗ1846 fzero (fsuc fzero) = refl
orth₄₅ₗ1846 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1846 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1846 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1846 = line-bound≡ B₄₅ A₄₅ₗ1846 9 refl

--   叶 1847: 路径 (12, 10, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1847 : Fin 3 → Fin 1
s₄₅ₗ1847 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1848: 路径 (12, 10, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1848 : Fin 3 → Fin 1
s₄₅ₗ1848 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1849: 路径 (12, 10, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1849 : Fin 3 → Fin 1
s₄₅ₗ1849 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1850: 路径 (12, 10, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1850 : Fin 3 → Fin 1
s₄₅ₗ1850 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1851: 路径 (12, 10, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1851 : Fin 1 → Fin 1
s₄₅ₗ1851 = (λ { fzero → fzero })

--   叶 1852: 路径 (12, 10, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1852 : Fin 1 → Fin 1
s₄₅ₗ1852 = (λ { fzero → fzero })

--   叶 1853: 路径 (12, 10, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1853 : Fin 3 → Fin 1
s₄₅ₗ1853 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1854: 路径 (12, 10, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1854 : Fin 3 → Fin 1
s₄₅ₗ1854 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1855: 路径 (12, 10, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1855 : Fin 3 → Fin 1
s₄₅ₗ1855 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1856: 路径 (12, 10, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1856 : Fin 3 → Fin 1
s₄₅ₗ1856 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1857: 路径 (12, 10, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1857 : Fin 1 → Fin 1
s₄₅ₗ1857 = (λ { fzero → fzero })

--   叶 1858: 路径 (12, 10, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1858 : Fin 1 → Fin 1
s₄₅ₗ1858 = (λ { fzero → fzero })

--   叶 1859: 路径 (12, 10, 7, 6, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1859 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1859 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1859 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1859 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1859 fzero fzero = refl
orth₄₅ₗ1859 fzero (fsuc fzero) = refl
orth₄₅ₗ1859 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1859 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1859 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1859 = line-bound≡ B₄₅ A₄₅ₗ1859 9 refl

--   叶 1860: 路径 (12, 10, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1860 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1860 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1860 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1860 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1860 fzero fzero = refl
orth₄₅ₗ1860 fzero (fsuc fzero) = refl
orth₄₅ₗ1860 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1860 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1860 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1860 = line-bound≡ B₄₅ A₄₅ₗ1860 9 refl

--   叶 1861: 路径 (12, 10, 7, 6, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1861 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1861 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1861 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1861 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1861 fzero fzero = refl
orth₄₅ₗ1861 fzero (fsuc fzero) = refl
orth₄₅ₗ1861 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1861 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1861 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1861 = line-bound≡ B₄₅ A₄₅ₗ1861 9 refl

--   叶 1862: 路径 (12, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1862 : Fin 2 → Fin 1
s₄₅ₗ1862 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1863: 路径 (12, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1863 : Fin 3 → Fin 1
s₄₅ₗ1863 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1864: 路径 (12, 10, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1864 : Fin 3 → Fin 1
s₄₅ₗ1864 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1865: 路径 (12, 10, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1865 : Fin 3 → Fin 1
s₄₅ₗ1865 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1866: 路径 (12, 10, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1866 : Fin 3 → Fin 1
s₄₅ₗ1866 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1867: 路径 (12, 10, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1867 : Fin 1 → Fin 1
s₄₅ₗ1867 = (λ { fzero → fzero })

--   叶 1868: 路径 (12, 10, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1868 : Fin 1 → Fin 1
s₄₅ₗ1868 = (λ { fzero → fzero })

--   叶 1869: 路径 (12, 10, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1869 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1869 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1869 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1869 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1869 fzero fzero = refl
orth₄₅ₗ1869 fzero (fsuc fzero) = refl
orth₄₅ₗ1869 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1869 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1869 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1869 = line-bound≡ B₄₅ A₄₅ₗ1869 9 refl

--   叶 1870: 路径 (12, 10, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1870 : Fin 3 → Fin 1
s₄₅ₗ1870 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1871: 路径 (12, 10, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1871 : Fin 3 → Fin 1
s₄₅ₗ1871 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1872: 路径 (12, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1872 : Fin 3 → Fin 1
s₄₅ₗ1872 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1873: 路径 (12, 10, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1873 : Fin 3 → Fin 1
s₄₅ₗ1873 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1874: 路径 (12, 10, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1874 : Fin 1 → Fin 1
s₄₅ₗ1874 = (λ { fzero → fzero })

--   叶 1875: 路径 (12, 10, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1875 : Fin 1 → Fin 1
s₄₅ₗ1875 = (λ { fzero → fzero })

--   叶 1876: 路径 (12, 10, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1876 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1876 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1876 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1876 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1876 fzero fzero = refl
orth₄₅ₗ1876 fzero (fsuc fzero) = refl
orth₄₅ₗ1876 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1876 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1876 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1876 = line-bound≡ B₄₅ A₄₅ₗ1876 9 refl

--   叶 1877: 路径 (12, 10, 8, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1877 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1877 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1877 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1877 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1877 fzero fzero = refl
orth₄₅ₗ1877 fzero (fsuc fzero) = refl
orth₄₅ₗ1877 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1877 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1877 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1877 = line-bound≡ B₄₅ A₄₅ₗ1877 9 refl

--   叶 1878: 路径 (12, 10, 8, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1878 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1878 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1878 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1878 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1878 fzero fzero = refl
orth₄₅ₗ1878 fzero (fsuc fzero) = refl
orth₄₅ₗ1878 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1878 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1878 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1878 = line-bound≡ B₄₅ A₄₅ₗ1878 9 refl

--   叶 1879: 路径 (12, 10, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1879 : Fin 3 → Fin 1
s₄₅ₗ1879 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1880: 路径 (12, 10, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1880 : Fin 3 → Fin 1
s₄₅ₗ1880 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1881: 路径 (12, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1881 : Fin 3 → Fin 1
s₄₅ₗ1881 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1882: 路径 (12, 10, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1882 : Fin 3 → Fin 1
s₄₅ₗ1882 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1883: 路径 (12, 10, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1883 : Fin 1 → Fin 1
s₄₅ₗ1883 = (λ { fzero → fzero })

--   叶 1884: 路径 (12, 10, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1884 : Fin 1 → Fin 1
s₄₅ₗ1884 = (λ { fzero → fzero })

--   叶 1885: 路径 (12, 10, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1885 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1885 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1885 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1885 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1885 fzero fzero = refl
orth₄₅ₗ1885 fzero (fsuc fzero) = refl
orth₄₅ₗ1885 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1885 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1885 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1885 = line-bound≡ B₄₅ A₄₅ₗ1885 9 refl

--   叶 1886: 路径 (12, 10, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1886 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1886 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1886 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1886 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1886 fzero fzero = refl
orth₄₅ₗ1886 fzero (fsuc fzero) = refl
orth₄₅ₗ1886 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1886 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1886 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1886 = line-bound≡ B₄₅ A₄₅ₗ1886 9 refl

--   叶 1887: 路径 (12, 10, 8, 7, 6), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1887 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1887 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1887 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1887 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1887 fzero fzero = refl
orth₄₅ₗ1887 fzero (fsuc fzero) = refl
orth₄₅ₗ1887 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1887 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1887 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1887 = line-bound≡ B₄₅ A₄₅ₗ1887 9 refl

--   叶 1888: 路径 (12, 10, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1888 : Fin 2 → Fin 1
s₄₅ₗ1888 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1889: 路径 (12, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1889 : Fin 2 → Fin 1
s₄₅ₗ1889 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1890: 路径 (12, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1890 : Fin 3 → Fin 1
s₄₅ₗ1890 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1891: 路径 (12, 10, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1891 : Fin 3 → Fin 1
s₄₅ₗ1891 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1892: 路径 (12, 10, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1892 : Fin 3 → Fin 1
s₄₅ₗ1892 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1893: 路径 (12, 10, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1893 : Fin 3 → Fin 1
s₄₅ₗ1893 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1894: 路径 (12, 10, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1894 : Fin 1 → Fin 1
s₄₅ₗ1894 = (λ { fzero → fzero })

--   叶 1895: 路径 (12, 10, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1895 : Fin 1 → Fin 1
s₄₅ₗ1895 = (λ { fzero → fzero })

--   叶 1896: 路径 (12, 10, 9, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1896 : Fin 3 → Fin 1
s₄₅ₗ1896 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1897: 路径 (12, 10, 9, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1897 : Fin 3 → Fin 1
s₄₅ₗ1897 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1898: 路径 (12, 10, 9, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1898 : Fin 3 → Fin 1
s₄₅ₗ1898 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1899: 路径 (12, 10, 9, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1899 : Fin 3 → Fin 1
s₄₅ₗ1899 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1900: 路径 (12, 10, 9, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1900 : Fin 1 → Fin 1
s₄₅ₗ1900 = (λ { fzero → fzero })

--   叶 1901: 路径 (12, 10, 9, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1901 : Fin 1 → Fin 1
s₄₅ₗ1901 = (λ { fzero → fzero })

--   叶 1902: 路径 (12, 10, 9, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1902 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1902 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1902 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1902 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1902 fzero fzero = refl
orth₄₅ₗ1902 fzero (fsuc fzero) = refl
orth₄₅ₗ1902 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1902 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1902 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1902 = line-bound≡ B₄₅ A₄₅ₗ1902 9 refl

--   叶 1903: 路径 (12, 10, 9, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1903 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1903 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1903 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1903 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1903 fzero fzero = refl
orth₄₅ₗ1903 fzero (fsuc fzero) = refl
orth₄₅ₗ1903 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1903 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1903 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1903 = line-bound≡ B₄₅ A₄₅ₗ1903 9 refl

--   叶 1904: 路径 (12, 10, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1904 : Fin 3 → Fin 1
s₄₅ₗ1904 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1905: 路径 (12, 10, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1905 : Fin 3 → Fin 1
s₄₅ₗ1905 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1906: 路径 (12, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1906 : Fin 3 → Fin 1
s₄₅ₗ1906 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1907: 路径 (12, 10, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1907 : Fin 3 → Fin 1
s₄₅ₗ1907 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1908: 路径 (12, 10, 9, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1908 : Fin 1 → Fin 1
s₄₅ₗ1908 = (λ { fzero → fzero })

--   叶 1909: 路径 (12, 10, 9, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1909 : Fin 1 → Fin 1
s₄₅ₗ1909 = (λ { fzero → fzero })

--   叶 1910: 路径 (12, 10, 9, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1910 : Fin 3 → Fin 1
s₄₅ₗ1910 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1911: 路径 (12, 10, 9, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1911 : Fin 3 → Fin 1
s₄₅ₗ1911 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1912: 路径 (12, 10, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1912 : Fin 3 → Fin 1
s₄₅ₗ1912 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1913: 路径 (12, 10, 9, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1913 : Fin 3 → Fin 1
s₄₅ₗ1913 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1914: 路径 (12, 10, 9, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1914 : Fin 1 → Fin 1
s₄₅ₗ1914 = (λ { fzero → fzero })

--   叶 1915: 路径 (12, 10, 9, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1915 : Fin 1 → Fin 1
s₄₅ₗ1915 = (λ { fzero → fzero })

--   叶 1916: 路径 (12, 10, 9, 6, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1916 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1916 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1916 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1916 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1916 fzero fzero = refl
orth₄₅ₗ1916 fzero (fsuc fzero) = refl
orth₄₅ₗ1916 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1916 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1916 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1916 = line-bound≡ B₄₅ A₄₅ₗ1916 9 refl

--   叶 1917: 路径 (12, 10, 9, 6, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1917 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1917 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1917 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1917 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1917 fzero fzero = refl
orth₄₅ₗ1917 fzero (fsuc fzero) = refl
orth₄₅ₗ1917 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1917 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1917 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1917 = line-bound≡ B₄₅ A₄₅ₗ1917 9 refl

--   叶 1918: 路径 (12, 10, 9, 6, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1918 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1918 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1918 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1918 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1918 fzero fzero = refl
orth₄₅ₗ1918 fzero (fsuc fzero) = refl
orth₄₅ₗ1918 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1918 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1918 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1918 = line-bound≡ B₄₅ A₄₅ₗ1918 9 refl

--   叶 1919: 路径 (12, 10, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1919 : Fin 3 → Fin 1
s₄₅ₗ1919 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1920: 路径 (12, 10, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1920 : Fin 3 → Fin 1
s₄₅ₗ1920 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1921: 路径 (12, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1921 : Fin 3 → Fin 1
s₄₅ₗ1921 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1922: 路径 (12, 10, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1922 : Fin 3 → Fin 1
s₄₅ₗ1922 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1923: 路径 (12, 10, 9, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1923 : Fin 1 → Fin 1
s₄₅ₗ1923 = (λ { fzero → fzero })

--   叶 1924: 路径 (12, 10, 9, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1924 : Fin 1 → Fin 1
s₄₅ₗ1924 = (λ { fzero → fzero })

--   叶 1925: 路径 (12, 10, 9, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1925 : Fin 3 → Fin 1
s₄₅ₗ1925 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1926: 路径 (12, 10, 9, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1926 : Fin 3 → Fin 1
s₄₅ₗ1926 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1927: 路径 (12, 10, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1927 : Fin 3 → Fin 1
s₄₅ₗ1927 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1928: 路径 (12, 10, 9, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1928 : Fin 3 → Fin 1
s₄₅ₗ1928 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1929: 路径 (12, 10, 9, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1929 : Fin 1 → Fin 1
s₄₅ₗ1929 = (λ { fzero → fzero })

--   叶 1930: 路径 (12, 10, 9, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1930 : Fin 1 → Fin 1
s₄₅ₗ1930 = (λ { fzero → fzero })

--   叶 1931: 路径 (12, 10, 9, 7, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1931 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1931 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1931 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1931 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1931 fzero fzero = refl
orth₄₅ₗ1931 fzero (fsuc fzero) = refl
orth₄₅ₗ1931 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1931 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1931 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1931 = line-bound≡ B₄₅ A₄₅ₗ1931 9 refl

--   叶 1932: 路径 (12, 10, 9, 7, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1932 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1932 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1932 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1932 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1932 fzero fzero = refl
orth₄₅ₗ1932 fzero (fsuc fzero) = refl
orth₄₅ₗ1932 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1932 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1932 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1932 = line-bound≡ B₄₅ A₄₅ₗ1932 9 refl

--   叶 1933: 路径 (12, 10, 9, 7, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1933 : Fin 3 → Fin 1
s₄₅ₗ1933 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1934: 路径 (12, 10, 9, 7, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1934 : Fin 3 → Fin 1
s₄₅ₗ1934 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1935: 路径 (12, 10, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1935 : Fin 3 → Fin 1
s₄₅ₗ1935 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1936: 路径 (12, 10, 9, 7, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1936 : Fin 3 → Fin 1
s₄₅ₗ1936 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1937: 路径 (12, 10, 9, 7, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1937 : Fin 1 → Fin 1
s₄₅ₗ1937 = (λ { fzero → fzero })

--   叶 1938: 路径 (12, 10, 9, 7, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1938 : Fin 1 → Fin 1
s₄₅ₗ1938 = (λ { fzero → fzero })

--   叶 1939: 路径 (12, 10, 9, 7, 6, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1939 : Fin 3 → Fin 1
s₄₅ₗ1939 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1940: 路径 (12, 10, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1940 : Fin 3 → Fin 1
s₄₅ₗ1940 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1941: 路径 (12, 10, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1941 : Fin 3 → Fin 1
s₄₅ₗ1941 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1942: 路径 (12, 10, 9, 7, 6, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1942 : Fin 3 → Fin 1
s₄₅ₗ1942 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1943: 路径 (12, 10, 9, 7, 6, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1943 : Fin 1 → Fin 1
s₄₅ₗ1943 = (λ { fzero → fzero })

--   叶 1944: 路径 (12, 10, 9, 7, 6, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1944 : Fin 1 → Fin 1
s₄₅ₗ1944 = (λ { fzero → fzero })

--   叶 1945: 路径 (12, 10, 9, 7, 6, 4, 4), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1945 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1945 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1945 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1945 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1945 fzero fzero = refl
orth₄₅ₗ1945 fzero (fsuc fzero) = refl
orth₄₅ₗ1945 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1945 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1945 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1945 = line-bound≡ B₄₅ A₄₅ₗ1945 9 refl

--   叶 1946: 路径 (12, 10, 9, 7, 6, 5), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1946 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1946 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1946 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1946 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1946 fzero fzero = refl
orth₄₅ₗ1946 fzero (fsuc fzero) = refl
orth₄₅ₗ1946 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1946 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1946 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1946 = line-bound≡ B₄₅ A₄₅ₗ1946 9 refl

--   叶 1947: 路径 (12, 10, 9, 7, 6, 6), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1947 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1947 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1947 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1947 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1947 fzero fzero = refl
orth₄₅ₗ1947 fzero (fsuc fzero) = refl
orth₄₅ₗ1947 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1947 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1947 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1947 = line-bound≡ B₄₅ A₄₅ₗ1947 9 refl

--   叶 1948: 路径 (12, 10, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1948 : Fin 2 → Fin 1
s₄₅ₗ1948 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1949: 路径 (12, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1949 : Fin 3 → Fin 1
s₄₅ₗ1949 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1950: 路径 (12, 10, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1950 : Fin 3 → Fin 1
s₄₅ₗ1950 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1951: 路径 (12, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1951 : Fin 3 → Fin 1
s₄₅ₗ1951 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1952: 路径 (12, 10, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1952 : Fin 3 → Fin 1
s₄₅ₗ1952 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1953: 路径 (12, 10, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1953 : Fin 1 → Fin 1
s₄₅ₗ1953 = (λ { fzero → fzero })

--   叶 1954: 路径 (12, 10, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1954 : Fin 1 → Fin 1
s₄₅ₗ1954 = (λ { fzero → fzero })

--   叶 1955: 路径 (12, 10, 9, 8, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1955 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1955 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1955 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1955 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1955 fzero fzero = refl
orth₄₅ₗ1955 fzero (fsuc fzero) = refl
orth₄₅ₗ1955 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1955 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1955 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1955 = line-bound≡ B₄₅ A₄₅ₗ1955 9 refl

--   叶 1956: 路径 (12, 10, 9, 8, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1956 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1956 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1956 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1956 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1956 fzero fzero = refl
orth₄₅ₗ1956 fzero (fsuc fzero) = refl
orth₄₅ₗ1956 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1956 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1956 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1956 = line-bound≡ B₄₅ A₄₅ₗ1956 9 refl

--   叶 1957: 路径 (12, 10, 9, 8, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1957 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1957 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1957 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1957 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1957 fzero fzero = refl
orth₄₅ₗ1957 fzero (fsuc fzero) = refl
orth₄₅ₗ1957 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1957 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1957 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1957 = line-bound≡ B₄₅ A₄₅ₗ1957 9 refl

--   叶 1958: 路径 (12, 10, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1958 : Fin 3 → Fin 1
s₄₅ₗ1958 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1959: 路径 (12, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1959 : Fin 3 → Fin 1
s₄₅ₗ1959 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1960: 路径 (12, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1960 : Fin 3 → Fin 1
s₄₅ₗ1960 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1961: 路径 (12, 10, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1961 : Fin 3 → Fin 1
s₄₅ₗ1961 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1962: 路径 (12, 10, 9, 8, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1962 : Fin 1 → Fin 1
s₄₅ₗ1962 = (λ { fzero → fzero })

--   叶 1963: 路径 (12, 10, 9, 8, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1963 : Fin 1 → Fin 1
s₄₅ₗ1963 = (λ { fzero → fzero })

--   叶 1964: 路径 (12, 10, 9, 8, 7, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1964 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1964 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1964 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1964 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1964 fzero fzero = refl
orth₄₅ₗ1964 fzero (fsuc fzero) = refl
orth₄₅ₗ1964 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1964 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1964 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1964 = line-bound≡ B₄₅ A₄₅ₗ1964 9 refl

--   叶 1965: 路径 (12, 10, 9, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1965 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1965 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1965 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1965 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1965 fzero fzero = refl
orth₄₅ₗ1965 fzero (fsuc fzero) = refl
orth₄₅ₗ1965 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1965 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1965 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1965 = line-bound≡ B₄₅ A₄₅ₗ1965 9 refl

--   叶 1966: 路径 (12, 10, 9, 8, 7, 6), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1966 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1966 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1966 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1966 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1966 fzero fzero = refl
orth₄₅ₗ1966 fzero (fsuc fzero) = refl
orth₄₅ₗ1966 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1966 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1966 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1966 = line-bound≡ B₄₅ A₄₅ₗ1966 9 refl

--   叶 1967: 路径 (12, 10, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1967 : Fin 2 → Fin 1
s₄₅ₗ1967 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1968: 路径 (12, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1968 : Fin 2 → Fin 1
s₄₅ₗ1968 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1969: 路径 (12, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1969 : Fin 2 → Fin 1
s₄₅ₗ1969 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1970: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₅ₗ1970 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₅ₚ10 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1970 fzero fzero = refl
orth₄₅ₗ1970 fzero (fsuc fzero) = refl
orth₄₅ₗ1970 (fsuc fzero) fzero = refl
orth₄₅ₗ1970 (fsuc fzero) (fsuc fzero) = refl

--   叶 1971: 路径 (12, 11, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1971 : Fin 3 → Fin 1
s₄₅ₗ1971 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1972: 路径 (12, 11, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1972 : Fin 3 → Fin 1
s₄₅ₗ1972 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1973: 路径 (12, 11, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1973 : Fin 3 → Fin 1
s₄₅ₗ1973 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1974: 路径 (12, 11, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1974 : Fin 3 → Fin 1
s₄₅ₗ1974 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1975: 路径 (12, 11, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1975 : Fin 1 → Fin 1
s₄₅ₗ1975 = (λ { fzero → fzero })

--   叶 1976: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1976 : Fin 1 → Fin 1
s₄₅ₗ1976 = (λ { fzero → fzero })

--   叶 1977: 路径 (12, 11, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1977 : Fin 3 → Fin 1
s₄₅ₗ1977 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1978: 路径 (12, 11, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1978 : Fin 3 → Fin 1
s₄₅ₗ1978 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1979: 路径 (12, 11, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1979 : Fin 3 → Fin 1
s₄₅ₗ1979 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1980: 路径 (12, 11, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1980 : Fin 3 → Fin 1
s₄₅ₗ1980 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1981: 路径 (12, 11, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1981 : Fin 1 → Fin 1
s₄₅ₗ1981 = (λ { fzero → fzero })

--   叶 1982: 路径 (12, 11, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1982 : Fin 1 → Fin 1
s₄₅ₗ1982 = (λ { fzero → fzero })

--   叶 1983: 路径 (12, 11, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1983 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1983 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1983 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1983 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1983 fzero fzero = refl
orth₄₅ₗ1983 fzero (fsuc fzero) = refl
orth₄₅ₗ1983 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1983 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1983 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1983 = line-bound≡ B₄₅ A₄₅ₗ1983 9 refl

--   叶 1984: 路径 (12, 11, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1984 : Fin 3 → Fin 1
s₄₅ₗ1984 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1985: 路径 (12, 11, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1985 : Fin 3 → Fin 1
s₄₅ₗ1985 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1986: 路径 (12, 11, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1986 : Fin 3 → Fin 1
s₄₅ₗ1986 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1987: 路径 (12, 11, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1987 : Fin 3 → Fin 1
s₄₅ₗ1987 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1988: 路径 (12, 11, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1988 : Fin 1 → Fin 1
s₄₅ₗ1988 = (λ { fzero → fzero })

--   叶 1989: 路径 (12, 11, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1989 : Fin 1 → Fin 1
s₄₅ₗ1989 = (λ { fzero → fzero })

--   叶 1990: 路径 (12, 11, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1990 : Fin 3 → Fin 1
s₄₅ₗ1990 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1991: 路径 (12, 11, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1991 : Fin 3 → Fin 1
s₄₅ₗ1991 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1992: 路径 (12, 11, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1992 : Fin 3 → Fin 1
s₄₅ₗ1992 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1993: 路径 (12, 11, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1993 : Fin 3 → Fin 1
s₄₅ₗ1993 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1994: 路径 (12, 11, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1994 : Fin 1 → Fin 1
s₄₅ₗ1994 = (λ { fzero → fzero })

--   叶 1995: 路径 (12, 11, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1995 : Fin 1 → Fin 1
s₄₅ₗ1995 = (λ { fzero → fzero })

--   叶 1996: 路径 (12, 11, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1996 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1996 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ1996 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1996 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1996 fzero fzero = refl
orth₄₅ₗ1996 fzero (fsuc fzero) = refl
orth₄₅ₗ1996 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1996 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1996 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1996 = line-bound≡ B₄₅ A₄₅ₗ1996 9 refl

--   叶 1997: 路径 (12, 11, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1997 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1997 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1997 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1997 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1997 fzero fzero = refl
orth₄₅ₗ1997 fzero (fsuc fzero) = refl
orth₄₅ₗ1997 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1997 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1997 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1997 = line-bound≡ B₄₅ A₄₅ₗ1997 9 refl

--   叶 1998: 路径 (12, 11, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1998 : Fin 3 → Fin 1
s₄₅ₗ1998 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1999: 路径 (12, 11, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1999 : Fin 3 → Fin 1
s₄₅ₗ1999 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2000: 路径 (12, 11, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2000 : Fin 3 → Fin 1
s₄₅ₗ2000 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2001: 路径 (12, 11, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2001 : Fin 3 → Fin 1
s₄₅ₗ2001 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2002: 路径 (12, 11, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2002 : Fin 1 → Fin 1
s₄₅ₗ2002 = (λ { fzero → fzero })

--   叶 2003: 路径 (12, 11, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2003 : Fin 1 → Fin 1
s₄₅ₗ2003 = (λ { fzero → fzero })

--   叶 2004: 路径 (12, 11, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2004 : Fin 3 → Fin 1
s₄₅ₗ2004 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2005: 路径 (12, 11, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2005 : Fin 3 → Fin 1
s₄₅ₗ2005 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2006: 路径 (12, 11, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2006 : Fin 3 → Fin 1
s₄₅ₗ2006 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2007: 路径 (12, 11, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2007 : Fin 3 → Fin 1
s₄₅ₗ2007 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2008: 路径 (12, 11, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2008 : Fin 1 → Fin 1
s₄₅ₗ2008 = (λ { fzero → fzero })

--   叶 2009: 路径 (12, 11, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2009 : Fin 1 → Fin 1
s₄₅ₗ2009 = (λ { fzero → fzero })

--   叶 2010: 路径 (12, 11, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2010 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2010 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2010 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2010 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2010 fzero fzero = refl
orth₄₅ₗ2010 fzero (fsuc fzero) = refl
orth₄₅ₗ2010 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2010 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2010 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2010 = line-bound≡ B₄₅ A₄₅ₗ2010 9 refl

--   叶 2011: 路径 (12, 11, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2011 : Fin 3 → Fin 1
s₄₅ₗ2011 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2012: 路径 (12, 11, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2012 : Fin 3 → Fin 1
s₄₅ₗ2012 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2013: 路径 (12, 11, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2013 : Fin 3 → Fin 1
s₄₅ₗ2013 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2014: 路径 (12, 11, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2014 : Fin 3 → Fin 1
s₄₅ₗ2014 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2015: 路径 (12, 11, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2015 : Fin 1 → Fin 1
s₄₅ₗ2015 = (λ { fzero → fzero })

--   叶 2016: 路径 (12, 11, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2016 : Fin 1 → Fin 1
s₄₅ₗ2016 = (λ { fzero → fzero })

--   叶 2017: 路径 (12, 11, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2017 : Fin 3 → Fin 1
s₄₅ₗ2017 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2018: 路径 (12, 11, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2018 : Fin 3 → Fin 1
s₄₅ₗ2018 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2019: 路径 (12, 11, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2019 : Fin 3 → Fin 1
s₄₅ₗ2019 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2020: 路径 (12, 11, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2020 : Fin 3 → Fin 1
s₄₅ₗ2020 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2021: 路径 (12, 11, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2021 : Fin 1 → Fin 1
s₄₅ₗ2021 = (λ { fzero → fzero })

--   叶 2022: 路径 (12, 11, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2022 : Fin 1 → Fin 1
s₄₅ₗ2022 = (λ { fzero → fzero })

--   叶 2023: 路径 (12, 11, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2023 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2023 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2023 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2023 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2023 fzero fzero = refl
orth₄₅ₗ2023 fzero (fsuc fzero) = refl
orth₄₅ₗ2023 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2023 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2023 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2023 = line-bound≡ B₄₅ A₄₅ₗ2023 9 refl

--   叶 2024: 路径 (12, 11, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2024 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2024 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2024 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2024 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2024 fzero fzero = refl
orth₄₅ₗ2024 fzero (fsuc fzero) = refl
orth₄₅ₗ2024 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2024 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2024 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2024 = line-bound≡ B₄₅ A₄₅ₗ2024 9 refl

--   叶 2025: 路径 (12, 11, 6, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2025 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2025 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2025 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2025 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2025 fzero fzero = refl
orth₄₅ₗ2025 fzero (fsuc fzero) = refl
orth₄₅ₗ2025 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2025 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2025 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2025 = line-bound≡ B₄₅ A₄₅ₗ2025 9 refl

--   叶 2026: 路径 (12, 11, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2026 : Fin 3 → Fin 1
s₄₅ₗ2026 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2027: 路径 (12, 11, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2027 : Fin 3 → Fin 1
s₄₅ₗ2027 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2028: 路径 (12, 11, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2028 : Fin 3 → Fin 1
s₄₅ₗ2028 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2029: 路径 (12, 11, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2029 : Fin 3 → Fin 1
s₄₅ₗ2029 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2030: 路径 (12, 11, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2030 : Fin 1 → Fin 1
s₄₅ₗ2030 = (λ { fzero → fzero })

--   叶 2031: 路径 (12, 11, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2031 : Fin 1 → Fin 1
s₄₅ₗ2031 = (λ { fzero → fzero })

--   叶 2032: 路径 (12, 11, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2032 : Fin 3 → Fin 1
s₄₅ₗ2032 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2033: 路径 (12, 11, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2033 : Fin 3 → Fin 1
s₄₅ₗ2033 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2034: 路径 (12, 11, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2034 : Fin 3 → Fin 1
s₄₅ₗ2034 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2035: 路径 (12, 11, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2035 : Fin 3 → Fin 1
s₄₅ₗ2035 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2036: 路径 (12, 11, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2036 : Fin 1 → Fin 1
s₄₅ₗ2036 = (λ { fzero → fzero })

--   叶 2037: 路径 (12, 11, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2037 : Fin 1 → Fin 1
s₄₅ₗ2037 = (λ { fzero → fzero })

--   叶 2038: 路径 (12, 11, 7, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2038 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2038 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2038 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2038 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2038 fzero fzero = refl
orth₄₅ₗ2038 fzero (fsuc fzero) = refl
orth₄₅ₗ2038 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2038 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2038 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2038 = line-bound≡ B₄₅ A₄₅ₗ2038 9 refl

--   叶 2039: 路径 (12, 11, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2039 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2039 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2039 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2039 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2039 fzero fzero = refl
orth₄₅ₗ2039 fzero (fsuc fzero) = refl
orth₄₅ₗ2039 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2039 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2039 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2039 = line-bound≡ B₄₅ A₄₅ₗ2039 9 refl

--   叶 2040: 路径 (12, 11, 7, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2040 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2040 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2040 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2040 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2040 fzero fzero = refl
orth₄₅ₗ2040 fzero (fsuc fzero) = refl
orth₄₅ₗ2040 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2040 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2040 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2040 = line-bound≡ B₄₅ A₄₅ₗ2040 9 refl

--   叶 2041: 路径 (12, 11, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2041 : Fin 2 → Fin 1
s₄₅ₗ2041 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2042: 路径 (12, 11, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2042 : Fin 3 → Fin 1
s₄₅ₗ2042 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2043: 路径 (12, 11, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2043 : Fin 3 → Fin 1
s₄₅ₗ2043 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2044: 路径 (12, 11, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2044 : Fin 3 → Fin 1
s₄₅ₗ2044 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2045: 路径 (12, 11, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2045 : Fin 3 → Fin 1
s₄₅ₗ2045 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2046: 路径 (12, 11, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2046 : Fin 1 → Fin 1
s₄₅ₗ2046 = (λ { fzero → fzero })

--   叶 2047: 路径 (12, 11, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2047 : Fin 1 → Fin 1
s₄₅ₗ2047 = (λ { fzero → fzero })

--   叶 2048: 路径 (12, 11, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2048 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2048 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2048 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2048 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2048 fzero fzero = refl
orth₄₅ₗ2048 fzero (fsuc fzero) = refl
orth₄₅ₗ2048 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2048 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2048 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2048 = line-bound≡ B₄₅ A₄₅ₗ2048 9 refl

--   叶 2049: 路径 (12, 11, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2049 : Fin 3 → Fin 1
s₄₅ₗ2049 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2050: 路径 (12, 11, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2050 : Fin 3 → Fin 1
s₄₅ₗ2050 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2051: 路径 (12, 11, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2051 : Fin 3 → Fin 1
s₄₅ₗ2051 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2052: 路径 (12, 11, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2052 : Fin 3 → Fin 1
s₄₅ₗ2052 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2053: 路径 (12, 11, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2053 : Fin 1 → Fin 1
s₄₅ₗ2053 = (λ { fzero → fzero })

--   叶 2054: 路径 (12, 11, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2054 : Fin 1 → Fin 1
s₄₅ₗ2054 = (λ { fzero → fzero })

--   叶 2055: 路径 (12, 11, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2055 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2055 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2055 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2055 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2055 fzero fzero = refl
orth₄₅ₗ2055 fzero (fsuc fzero) = refl
orth₄₅ₗ2055 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2055 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2055 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2055 = line-bound≡ B₄₅ A₄₅ₗ2055 9 refl

--   叶 2056: 路径 (12, 11, 8, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2056 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2056 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2056 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2056 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2056 fzero fzero = refl
orth₄₅ₗ2056 fzero (fsuc fzero) = refl
orth₄₅ₗ2056 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2056 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2056 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2056 = line-bound≡ B₄₅ A₄₅ₗ2056 9 refl

--   叶 2057: 路径 (12, 11, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2057 : Fin 3 → Fin 1
s₄₅ₗ2057 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2058: 路径 (12, 11, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2058 : Fin 3 → Fin 1
s₄₅ₗ2058 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2059: 路径 (12, 11, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2059 : Fin 3 → Fin 1
s₄₅ₗ2059 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2060: 路径 (12, 11, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2060 : Fin 3 → Fin 1
s₄₅ₗ2060 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2061: 路径 (12, 11, 8, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2061 : Fin 1 → Fin 1
s₄₅ₗ2061 = (λ { fzero → fzero })

--   叶 2062: 路径 (12, 11, 8, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2062 : Fin 1 → Fin 1
s₄₅ₗ2062 = (λ { fzero → fzero })

--   叶 2063: 路径 (12, 11, 8, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2063 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2063 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2063 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2063 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2063 fzero fzero = refl
orth₄₅ₗ2063 fzero (fsuc fzero) = refl
orth₄₅ₗ2063 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2063 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2063 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2063 = line-bound≡ B₄₅ A₄₅ₗ2063 9 refl

--   叶 2064: 路径 (12, 11, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2064 : Fin 3 → Fin 1
s₄₅ₗ2064 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2065: 路径 (12, 11, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2065 : Fin 3 → Fin 1
s₄₅ₗ2065 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2066: 路径 (12, 11, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2066 : Fin 3 → Fin 1
s₄₅ₗ2066 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2067: 路径 (12, 11, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2067 : Fin 3 → Fin 1
s₄₅ₗ2067 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2068: 路径 (12, 11, 8, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2068 : Fin 1 → Fin 1
s₄₅ₗ2068 = (λ { fzero → fzero })

--   叶 2069: 路径 (12, 11, 8, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2069 : Fin 1 → Fin 1
s₄₅ₗ2069 = (λ { fzero → fzero })

--   叶 2070: 路径 (12, 11, 8, 6, 5, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2070 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2070 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2070 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2070 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ2070 fzero fzero = refl
orth₄₅ₗ2070 fzero (fsuc fzero) = refl
orth₄₅ₗ2070 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2070 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2070 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2070 = line-bound≡ B₄₅ A₄₅ₗ2070 9 refl

--   叶 2071: 路径 (12, 11, 8, 6, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2071 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2071 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2071 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2071 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2071 fzero fzero = refl
orth₄₅ₗ2071 fzero (fsuc fzero) = refl
orth₄₅ₗ2071 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2071 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2071 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2071 = line-bound≡ B₄₅ A₄₅ₗ2071 9 refl

--   叶 2072: 路径 (12, 11, 8, 6, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2072 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2072 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2072 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2072 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2072 fzero fzero = refl
orth₄₅ₗ2072 fzero (fsuc fzero) = refl
orth₄₅ₗ2072 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2072 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2072 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2072 = line-bound≡ B₄₅ A₄₅ₗ2072 9 refl

--   叶 2073: 路径 (12, 11, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2073 : Fin 3 → Fin 1
s₄₅ₗ2073 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2074: 路径 (12, 11, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2074 : Fin 3 → Fin 1
s₄₅ₗ2074 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2075: 路径 (12, 11, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2075 : Fin 3 → Fin 1
s₄₅ₗ2075 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2076: 路径 (12, 11, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2076 : Fin 3 → Fin 1
s₄₅ₗ2076 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2077: 路径 (12, 11, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2077 : Fin 1 → Fin 1
s₄₅ₗ2077 = (λ { fzero → fzero })

--   叶 2078: 路径 (12, 11, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2078 : Fin 1 → Fin 1
s₄₅ₗ2078 = (λ { fzero → fzero })

--   叶 2079: 路径 (12, 11, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2079 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2079 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2079 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2079 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2079 fzero fzero = refl
orth₄₅ₗ2079 fzero (fsuc fzero) = refl
orth₄₅ₗ2079 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2079 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2079 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2079 = line-bound≡ B₄₅ A₄₅ₗ2079 9 refl

--   叶 2080: 路径 (12, 11, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2080 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2080 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2080 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2080 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2080 fzero fzero = refl
orth₄₅ₗ2080 fzero (fsuc fzero) = refl
orth₄₅ₗ2080 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2080 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2080 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2080 = line-bound≡ B₄₅ A₄₅ₗ2080 9 refl

--   叶 2081: 路径 (12, 11, 8, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2081 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2081 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2081 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2081 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2081 fzero fzero = refl
orth₄₅ₗ2081 fzero (fsuc fzero) = refl
orth₄₅ₗ2081 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2081 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2081 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2081 = line-bound≡ B₄₅ A₄₅ₗ2081 9 refl

--   叶 2082: 路径 (12, 11, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2082 : Fin 2 → Fin 1
s₄₅ₗ2082 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2083: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2083 : Fin 2 → Fin 1
s₄₅ₗ2083 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2084: 路径 (12, 11, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2084 : Fin 3 → Fin 1
s₄₅ₗ2084 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2085: 路径 (12, 11, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2085 : Fin 3 → Fin 1
s₄₅ₗ2085 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2086: 路径 (12, 11, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2086 : Fin 3 → Fin 1
s₄₅ₗ2086 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2087: 路径 (12, 11, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2087 : Fin 3 → Fin 1
s₄₅ₗ2087 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2088: 路径 (12, 11, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2088 : Fin 1 → Fin 1
s₄₅ₗ2088 = (λ { fzero → fzero })

--   叶 2089: 路径 (12, 11, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2089 : Fin 1 → Fin 1
s₄₅ₗ2089 = (λ { fzero → fzero })

--   叶 2090: 路径 (12, 11, 9, 4), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2090 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2090 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2090 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2090 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2090 fzero fzero = refl
orth₄₅ₗ2090 fzero (fsuc fzero) = refl
orth₄₅ₗ2090 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2090 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2090 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2090 = line-bound≡ B₄₅ A₄₅ₗ2090 9 refl

--   叶 2091: 路径 (12, 11, 9, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2091 : Fin 3 → Fin 1
s₄₅ₗ2091 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2092: 路径 (12, 11, 9, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2092 : Fin 3 → Fin 1
s₄₅ₗ2092 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2093: 路径 (12, 11, 9, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2093 : Fin 3 → Fin 1
s₄₅ₗ2093 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2094: 路径 (12, 11, 9, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2094 : Fin 3 → Fin 1
s₄₅ₗ2094 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2095: 路径 (12, 11, 9, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2095 : Fin 1 → Fin 1
s₄₅ₗ2095 = (λ { fzero → fzero })

--   叶 2096: 路径 (12, 11, 9, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2096 : Fin 1 → Fin 1
s₄₅ₗ2096 = (λ { fzero → fzero })

--   叶 2097: 路径 (12, 11, 9, 5, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2097 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2097 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2097 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2097 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2097 fzero fzero = refl
orth₄₅ₗ2097 fzero (fsuc fzero) = refl
orth₄₅ₗ2097 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2097 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2097 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2097 = line-bound≡ B₄₅ A₄₅ₗ2097 9 refl

--   叶 2098: 路径 (12, 11, 9, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2098 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2098 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2098 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2098 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2098 fzero fzero = refl
orth₄₅ₗ2098 fzero (fsuc fzero) = refl
orth₄₅ₗ2098 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2098 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2098 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2098 = line-bound≡ B₄₅ A₄₅ₗ2098 9 refl

--   叶 2099: 路径 (12, 11, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2099 : Fin 3 → Fin 1
s₄₅ₗ2099 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2100: 路径 (12, 11, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2100 : Fin 3 → Fin 1
s₄₅ₗ2100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2101: 路径 (12, 11, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2101 : Fin 3 → Fin 1
s₄₅ₗ2101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2102: 路径 (12, 11, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2102 : Fin 3 → Fin 1
s₄₅ₗ2102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2103: 路径 (12, 11, 9, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2103 : Fin 1 → Fin 1
s₄₅ₗ2103 = (λ { fzero → fzero })

--   叶 2104: 路径 (12, 11, 9, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2104 : Fin 1 → Fin 1
s₄₅ₗ2104 = (λ { fzero → fzero })

--   叶 2105: 路径 (12, 11, 9, 6, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2105 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2105 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2105 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2105 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2105 fzero fzero = refl
orth₄₅ₗ2105 fzero (fsuc fzero) = refl
orth₄₅ₗ2105 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2105 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2105 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2105 = line-bound≡ B₄₅ A₄₅ₗ2105 9 refl

--   叶 2106: 路径 (12, 11, 9, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2106 : Fin 3 → Fin 1
s₄₅ₗ2106 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2107: 路径 (12, 11, 9, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2107 : Fin 3 → Fin 1
s₄₅ₗ2107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2108: 路径 (12, 11, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2108 : Fin 3 → Fin 1
s₄₅ₗ2108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2109: 路径 (12, 11, 9, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2109 : Fin 3 → Fin 1
s₄₅ₗ2109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2110: 路径 (12, 11, 9, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2110 : Fin 1 → Fin 1
s₄₅ₗ2110 = (λ { fzero → fzero })

--   叶 2111: 路径 (12, 11, 9, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2111 : Fin 1 → Fin 1
s₄₅ₗ2111 = (λ { fzero → fzero })

--   叶 2112: 路径 (12, 11, 9, 6, 5, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2112 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2112 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2112 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2112 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ2112 fzero fzero = refl
orth₄₅ₗ2112 fzero (fsuc fzero) = refl
orth₄₅ₗ2112 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2112 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2112 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2112 = line-bound≡ B₄₅ A₄₅ₗ2112 9 refl

--   叶 2113: 路径 (12, 11, 9, 6, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2113 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2113 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2113 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2113 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2113 fzero fzero = refl
orth₄₅ₗ2113 fzero (fsuc fzero) = refl
orth₄₅ₗ2113 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2113 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2113 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2113 = line-bound≡ B₄₅ A₄₅ₗ2113 9 refl

--   叶 2114: 路径 (12, 11, 9, 6, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2114 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2114 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2114 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2114 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2114 fzero fzero = refl
orth₄₅ₗ2114 fzero (fsuc fzero) = refl
orth₄₅ₗ2114 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2114 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2114 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2114 = line-bound≡ B₄₅ A₄₅ₗ2114 9 refl

--   叶 2115: 路径 (12, 11, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2115 : Fin 3 → Fin 1
s₄₅ₗ2115 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2116: 路径 (12, 11, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2116 : Fin 3 → Fin 1
s₄₅ₗ2116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2117: 路径 (12, 11, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2117 : Fin 3 → Fin 1
s₄₅ₗ2117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2118: 路径 (12, 11, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2118 : Fin 3 → Fin 1
s₄₅ₗ2118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2119: 路径 (12, 11, 9, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2119 : Fin 1 → Fin 1
s₄₅ₗ2119 = (λ { fzero → fzero })

--   叶 2120: 路径 (12, 11, 9, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2120 : Fin 1 → Fin 1
s₄₅ₗ2120 = (λ { fzero → fzero })

--   叶 2121: 路径 (12, 11, 9, 7, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2121 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2121 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2121 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2121 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2121 fzero fzero = refl
orth₄₅ₗ2121 fzero (fsuc fzero) = refl
orth₄₅ₗ2121 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2121 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2121 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2121 = line-bound≡ B₄₅ A₄₅ₗ2121 9 refl

--   叶 2122: 路径 (12, 11, 9, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2122 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2122 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2122 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2122 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2122 fzero fzero = refl
orth₄₅ₗ2122 fzero (fsuc fzero) = refl
orth₄₅ₗ2122 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2122 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2122 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2122 = line-bound≡ B₄₅ A₄₅ₗ2122 9 refl

--   叶 2123: 路径 (12, 11, 9, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2123 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2123 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2123 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2123 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2123 fzero fzero = refl
orth₄₅ₗ2123 fzero (fsuc fzero) = refl
orth₄₅ₗ2123 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2123 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2123 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2123 = line-bound≡ B₄₅ A₄₅ₗ2123 9 refl

--   叶 2124: 路径 (12, 11, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2124 : Fin 2 → Fin 1
s₄₅ₗ2124 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2125: 路径 (12, 11, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2125 : Fin 3 → Fin 1
s₄₅ₗ2125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2126: 路径 (12, 11, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2126 : Fin 3 → Fin 1
s₄₅ₗ2126 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2127: 路径 (12, 11, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2127 : Fin 3 → Fin 1
s₄₅ₗ2127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2128: 路径 (12, 11, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2128 : Fin 3 → Fin 1
s₄₅ₗ2128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2129: 路径 (12, 11, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2129 : Fin 1 → Fin 1
s₄₅ₗ2129 = (λ { fzero → fzero })

--   叶 2130: 路径 (12, 11, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2130 : Fin 1 → Fin 1
s₄₅ₗ2130 = (λ { fzero → fzero })

--   叶 2131: 路径 (12, 11, 9, 8, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2131 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2131 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2131 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2131 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2131 fzero fzero = refl
orth₄₅ₗ2131 fzero (fsuc fzero) = refl
orth₄₅ₗ2131 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2131 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2131 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2131 = line-bound≡ B₄₅ A₄₅ₗ2131 9 refl

--   叶 2132: 路径 (12, 11, 9, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2132 : Fin 3 → Fin 1
s₄₅ₗ2132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2133: 路径 (12, 11, 9, 8, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2133 : Fin 3 → Fin 1
s₄₅ₗ2133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2134: 路径 (12, 11, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2134 : Fin 3 → Fin 1
s₄₅ₗ2134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2135: 路径 (12, 11, 9, 8, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2135 : Fin 3 → Fin 1
s₄₅ₗ2135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2136: 路径 (12, 11, 9, 8, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2136 : Fin 1 → Fin 1
s₄₅ₗ2136 = (λ { fzero → fzero })

--   叶 2137: 路径 (12, 11, 9, 8, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2137 : Fin 1 → Fin 1
s₄₅ₗ2137 = (λ { fzero → fzero })

--   叶 2138: 路径 (12, 11, 9, 8, 5, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2138 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2138 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2138 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2138 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ2138 fzero fzero = refl
orth₄₅ₗ2138 fzero (fsuc fzero) = refl
orth₄₅ₗ2138 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2138 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2138 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2138 = line-bound≡ B₄₅ A₄₅ₗ2138 9 refl

--   叶 2139: 路径 (12, 11, 9, 8, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2139 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2139 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2139 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2139 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2139 fzero fzero = refl
orth₄₅ₗ2139 fzero (fsuc fzero) = refl
orth₄₅ₗ2139 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2139 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2139 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2139 = line-bound≡ B₄₅ A₄₅ₗ2139 9 refl

--   叶 2140: 路径 (12, 11, 9, 8, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2140 : Fin 3 → Fin 1
s₄₅ₗ2140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2141: 路径 (12, 11, 9, 8, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2141 : Fin 3 → Fin 1
s₄₅ₗ2141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2142: 路径 (12, 11, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2142 : Fin 3 → Fin 1
s₄₅ₗ2142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2143: 路径 (12, 11, 9, 8, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2143 : Fin 3 → Fin 1
s₄₅ₗ2143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2144: 路径 (12, 11, 9, 8, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2144 : Fin 1 → Fin 1
s₄₅ₗ2144 = (λ { fzero → fzero })

--   叶 2145: 路径 (12, 11, 9, 8, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2145 : Fin 1 → Fin 1
s₄₅ₗ2145 = (λ { fzero → fzero })

--   叶 2146: 路径 (12, 11, 9, 8, 6, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2146 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2146 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2146 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2146 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ2146 fzero fzero = refl
orth₄₅ₗ2146 fzero (fsuc fzero) = refl
orth₄₅ₗ2146 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2146 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2146 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2146 = line-bound≡ B₄₅ A₄₅ₗ2146 9 refl

--   叶 2147: 路径 (12, 11, 9, 8, 6, 5, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2147 : Fin 3 → Fin 1
s₄₅ₗ2147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2148: 路径 (12, 11, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2148 : Fin 3 → Fin 1
s₄₅ₗ2148 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2149: 路径 (12, 11, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2149 : Fin 3 → Fin 1
s₄₅ₗ2149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2150: 路径 (12, 11, 9, 8, 6, 5, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2150 : Fin 3 → Fin 1
s₄₅ₗ2150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2151: 路径 (12, 11, 9, 8, 6, 5, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2151 : Fin 1 → Fin 1
s₄₅ₗ2151 = (λ { fzero → fzero })

--   叶 2152: 路径 (12, 11, 9, 8, 6, 5, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2152 : Fin 1 → Fin 1
s₄₅ₗ2152 = (λ { fzero → fzero })

--   叶 2153: 路径 (12, 11, 9, 8, 6, 5, 4), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2153 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2153 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2153 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2153 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ2153 fzero fzero = refl
orth₄₅ₗ2153 fzero (fsuc fzero) = refl
orth₄₅ₗ2153 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2153 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2153 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2153 = line-bound≡ B₄₅ A₄₅ₗ2153 9 refl

--   叶 2154: 路径 (12, 11, 9, 8, 6, 5, 5), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2154 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2154 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2154 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2154 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2154 fzero fzero = refl
orth₄₅ₗ2154 fzero (fsuc fzero) = refl
orth₄₅ₗ2154 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2154 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2154 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2154 = line-bound≡ B₄₅ A₄₅ₗ2154 9 refl

--   叶 2155: 路径 (12, 11, 9, 8, 6, 6), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2155 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2155 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ2155 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2155 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2155 fzero fzero = refl
orth₄₅ₗ2155 fzero (fsuc fzero) = refl
orth₄₅ₗ2155 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2155 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2155 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2155 = line-bound≡ B₄₅ A₄₅ₗ2155 9 refl

--   叶 2156: 路径 (12, 11, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2156 : Fin 3 → Fin 1
s₄₅ₗ2156 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2157: 路径 (12, 11, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2157 : Fin 3 → Fin 1
s₄₅ₗ2157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2158: 路径 (12, 11, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2158 : Fin 3 → Fin 1
s₄₅ₗ2158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2159: 路径 (12, 11, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2159 : Fin 3 → Fin 1
s₄₅ₗ2159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2160: 路径 (12, 11, 9, 8, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2160 : Fin 1 → Fin 1
s₄₅ₗ2160 = (λ { fzero → fzero })

--   叶 2161: 路径 (12, 11, 9, 8, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2161 : Fin 1 → Fin 1
s₄₅ₗ2161 = (λ { fzero → fzero })

--   叶 2162: 路径 (12, 11, 9, 8, 7, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2162 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2162 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2162 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2162 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ2162 fzero fzero = refl
orth₄₅ₗ2162 fzero (fsuc fzero) = refl
orth₄₅ₗ2162 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2162 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2162 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2162 = line-bound≡ B₄₅ A₄₅ₗ2162 9 refl

--   叶 2163: 路径 (12, 11, 9, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2163 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2163 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2163 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2163 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2163 fzero fzero = refl
orth₄₅ₗ2163 fzero (fsuc fzero) = refl
orth₄₅ₗ2163 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2163 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2163 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2163 = line-bound≡ B₄₅ A₄₅ₗ2163 9 refl

--   叶 2164: 路径 (12, 11, 9, 8, 7, 6), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2164 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2164 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2164 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2164 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2164 fzero fzero = refl
orth₄₅ₗ2164 fzero (fsuc fzero) = refl
orth₄₅ₗ2164 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2164 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2164 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2164 = line-bound≡ B₄₅ A₄₅ₗ2164 9 refl

--   叶 2165: 路径 (12, 11, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2165 : Fin 2 → Fin 1
s₄₅ₗ2165 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2166: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2166 : Fin 2 → Fin 1
s₄₅ₗ2166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2167: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2167 : Fin 2 → Fin 1
s₄₅ₗ2167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2168: 路径 (12, 11, 10, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2168 : Fin 3 → Fin 1
s₄₅ₗ2168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2169: 路径 (12, 11, 10, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2169 : Fin 3 → Fin 1
s₄₅ₗ2169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2170: 路径 (12, 11, 10, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2170 : Fin 3 → Fin 1
s₄₅ₗ2170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2171: 路径 (12, 11, 10, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2171 : Fin 3 → Fin 1
s₄₅ₗ2171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2172: 路径 (12, 11, 10, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2172 : Fin 1 → Fin 1
s₄₅ₗ2172 = (λ { fzero → fzero })

--   叶 2173: 路径 (12, 11, 10, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2173 : Fin 1 → Fin 1
s₄₅ₗ2173 = (λ { fzero → fzero })

--   叶 2174: 路径 (12, 11, 10, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2174 : Fin 3 → Fin 1
s₄₅ₗ2174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2175: 路径 (12, 11, 10, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2175 : Fin 3 → Fin 1
s₄₅ₗ2175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2176: 路径 (12, 11, 10, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2176 : Fin 3 → Fin 1
s₄₅ₗ2176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2177: 路径 (12, 11, 10, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2177 : Fin 3 → Fin 1
s₄₅ₗ2177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2178: 路径 (12, 11, 10, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2178 : Fin 1 → Fin 1
s₄₅ₗ2178 = (λ { fzero → fzero })

--   叶 2179: 路径 (12, 11, 10, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2179 : Fin 1 → Fin 1
s₄₅ₗ2179 = (λ { fzero → fzero })

--   叶 2180: 路径 (12, 11, 10, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2180 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2180 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2180 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2180 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2180 fzero fzero = refl
orth₄₅ₗ2180 fzero (fsuc fzero) = refl
orth₄₅ₗ2180 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2180 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2180 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2180 = line-bound≡ B₄₅ A₄₅ₗ2180 9 refl

--   叶 2181: 路径 (12, 11, 10, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2181 : Fin 3 → Fin 1
s₄₅ₗ2181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2182: 路径 (12, 11, 10, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2182 : Fin 3 → Fin 1
s₄₅ₗ2182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2183: 路径 (12, 11, 10, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2183 : Fin 3 → Fin 1
s₄₅ₗ2183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2184: 路径 (12, 11, 10, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2184 : Fin 3 → Fin 1
s₄₅ₗ2184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2185: 路径 (12, 11, 10, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2185 : Fin 1 → Fin 1
s₄₅ₗ2185 = (λ { fzero → fzero })

--   叶 2186: 路径 (12, 11, 10, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2186 : Fin 1 → Fin 1
s₄₅ₗ2186 = (λ { fzero → fzero })

--   叶 2187: 路径 (12, 11, 10, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2187 : Fin 3 → Fin 1
s₄₅ₗ2187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2188: 路径 (12, 11, 10, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2188 : Fin 3 → Fin 1
s₄₅ₗ2188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2189: 路径 (12, 11, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2189 : Fin 3 → Fin 1
s₄₅ₗ2189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2190: 路径 (12, 11, 10, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2190 : Fin 3 → Fin 1
s₄₅ₗ2190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2191: 路径 (12, 11, 10, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2191 : Fin 1 → Fin 1
s₄₅ₗ2191 = (λ { fzero → fzero })

--   叶 2192: 路径 (12, 11, 10, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2192 : Fin 1 → Fin 1
s₄₅ₗ2192 = (λ { fzero → fzero })

--   叶 2193: 路径 (12, 11, 10, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2193 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2193 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2193 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2193 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2193 fzero fzero = refl
orth₄₅ₗ2193 fzero (fsuc fzero) = refl
orth₄₅ₗ2193 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2193 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2193 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2193 = line-bound≡ B₄₅ A₄₅ₗ2193 9 refl

--   叶 2194: 路径 (12, 11, 10, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2194 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2194 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2194 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2194 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2194 fzero fzero = refl
orth₄₅ₗ2194 fzero (fsuc fzero) = refl
orth₄₅ₗ2194 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2194 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2194 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2194 = line-bound≡ B₄₅ A₄₅ₗ2194 9 refl

--   叶 2195: 路径 (12, 11, 10, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2195 : Fin 3 → Fin 1
s₄₅ₗ2195 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2196: 路径 (12, 11, 10, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2196 : Fin 3 → Fin 1
s₄₅ₗ2196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2197: 路径 (12, 11, 10, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2197 : Fin 3 → Fin 1
s₄₅ₗ2197 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2198: 路径 (12, 11, 10, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2198 : Fin 3 → Fin 1
s₄₅ₗ2198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2199: 路径 (12, 11, 10, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2199 : Fin 1 → Fin 1
s₄₅ₗ2199 = (λ { fzero → fzero })

--   叶 2200: 路径 (12, 11, 10, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2200 : Fin 1 → Fin 1
s₄₅ₗ2200 = (λ { fzero → fzero })

--   叶 2201: 路径 (12, 11, 10, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2201 : Fin 3 → Fin 1
s₄₅ₗ2201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2202: 路径 (12, 11, 10, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2202 : Fin 3 → Fin 1
s₄₅ₗ2202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2203: 路径 (12, 11, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2203 : Fin 3 → Fin 1
s₄₅ₗ2203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2204: 路径 (12, 11, 10, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2204 : Fin 3 → Fin 1
s₄₅ₗ2204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2205: 路径 (12, 11, 10, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2205 : Fin 1 → Fin 1
s₄₅ₗ2205 = (λ { fzero → fzero })

--   叶 2206: 路径 (12, 11, 10, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2206 : Fin 1 → Fin 1
s₄₅ₗ2206 = (λ { fzero → fzero })

--   叶 2207: 路径 (12, 11, 10, 6, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2207 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2207 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2207 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2207 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2207 fzero fzero = refl
orth₄₅ₗ2207 fzero (fsuc fzero) = refl
orth₄₅ₗ2207 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2207 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2207 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2207 = line-bound≡ B₄₅ A₄₅ₗ2207 9 refl

--   叶 2208: 路径 (12, 11, 10, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2208 : Fin 3 → Fin 1
s₄₅ₗ2208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2209: 路径 (12, 11, 10, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2209 : Fin 3 → Fin 1
s₄₅ₗ2209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2210: 路径 (12, 11, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2210 : Fin 3 → Fin 1
s₄₅ₗ2210 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2211: 路径 (12, 11, 10, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2211 : Fin 3 → Fin 1
s₄₅ₗ2211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2212: 路径 (12, 11, 10, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2212 : Fin 1 → Fin 1
s₄₅ₗ2212 = (λ { fzero → fzero })

--   叶 2213: 路径 (12, 11, 10, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2213 : Fin 1 → Fin 1
s₄₅ₗ2213 = (λ { fzero → fzero })

--   叶 2214: 路径 (12, 11, 10, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2214 : Fin 3 → Fin 1
s₄₅ₗ2214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2215: 路径 (12, 11, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2215 : Fin 3 → Fin 1
s₄₅ₗ2215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2216: 路径 (12, 11, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2216 : Fin 3 → Fin 1
s₄₅ₗ2216 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2217: 路径 (12, 11, 10, 6, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2217 : Fin 3 → Fin 1
s₄₅ₗ2217 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2218: 路径 (12, 11, 10, 6, 5, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2218 : Fin 1 → Fin 1
s₄₅ₗ2218 = (λ { fzero → fzero })

--   叶 2219: 路径 (12, 11, 10, 6, 5, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2219 : Fin 1 → Fin 1
s₄₅ₗ2219 = (λ { fzero → fzero })

--   叶 2220: 路径 (12, 11, 10, 6, 5, 4, 4), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2220 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2220 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2220 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2220 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2220 fzero fzero = refl
orth₄₅ₗ2220 fzero (fsuc fzero) = refl
orth₄₅ₗ2220 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2220 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2220 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2220 = line-bound≡ B₄₅ A₄₅ₗ2220 9 refl

--   叶 2221: 路径 (12, 11, 10, 6, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2221 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2221 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2221 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2221 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2221 fzero fzero = refl
orth₄₅ₗ2221 fzero (fsuc fzero) = refl
orth₄₅ₗ2221 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2221 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2221 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2221 = line-bound≡ B₄₅ A₄₅ₗ2221 9 refl

--   叶 2222: 路径 (12, 11, 10, 6, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2222 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2222 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2222 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2222 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2222 fzero fzero = refl
orth₄₅ₗ2222 fzero (fsuc fzero) = refl
orth₄₅ₗ2222 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2222 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2222 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2222 = line-bound≡ B₄₅ A₄₅ₗ2222 9 refl

--   叶 2223: 路径 (12, 11, 10, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2223 : Fin 3 → Fin 1
s₄₅ₗ2223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2224: 路径 (12, 11, 10, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2224 : Fin 3 → Fin 1
s₄₅ₗ2224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2225: 路径 (12, 11, 10, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2225 : Fin 3 → Fin 1
s₄₅ₗ2225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2226: 路径 (12, 11, 10, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2226 : Fin 3 → Fin 1
s₄₅ₗ2226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2227: 路径 (12, 11, 10, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2227 : Fin 1 → Fin 1
s₄₅ₗ2227 = (λ { fzero → fzero })

--   叶 2228: 路径 (12, 11, 10, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2228 : Fin 1 → Fin 1
s₄₅ₗ2228 = (λ { fzero → fzero })

--   叶 2229: 路径 (12, 11, 10, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2229 : Fin 3 → Fin 1
s₄₅ₗ2229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2230: 路径 (12, 11, 10, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2230 : Fin 3 → Fin 1
s₄₅ₗ2230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2231: 路径 (12, 11, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2231 : Fin 3 → Fin 1
s₄₅ₗ2231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2232: 路径 (12, 11, 10, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2232 : Fin 3 → Fin 1
s₄₅ₗ2232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2233: 路径 (12, 11, 10, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2233 : Fin 1 → Fin 1
s₄₅ₗ2233 = (λ { fzero → fzero })

--   叶 2234: 路径 (12, 11, 10, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2234 : Fin 1 → Fin 1
s₄₅ₗ2234 = (λ { fzero → fzero })

--   叶 2235: 路径 (12, 11, 10, 7, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2235 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2235 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2235 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2235 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2235 fzero fzero = refl
orth₄₅ₗ2235 fzero (fsuc fzero) = refl
orth₄₅ₗ2235 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2235 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2235 = line-bound≡ B₄₅ A₄₅ₗ2235 9 refl

--   叶 2236: 路径 (12, 11, 10, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2236 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2236 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2236 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2236 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2236 fzero fzero = refl
orth₄₅ₗ2236 fzero (fsuc fzero) = refl
orth₄₅ₗ2236 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2236 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2236 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2236 = line-bound≡ B₄₅ A₄₅ₗ2236 9 refl

--   叶 2237: 路径 (12, 11, 10, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2237 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2237 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2237 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2237 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2237 fzero fzero = refl
orth₄₅ₗ2237 fzero (fsuc fzero) = refl
orth₄₅ₗ2237 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2237 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2237 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2237 = line-bound≡ B₄₅ A₄₅ₗ2237 9 refl

--   叶 2238: 路径 (12, 11, 10, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2238 : Fin 2 → Fin 1
s₄₅ₗ2238 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2239: 路径 (12, 11, 10, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2239 : Fin 3 → Fin 1
s₄₅ₗ2239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2240: 路径 (12, 11, 10, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2240 : Fin 3 → Fin 1
s₄₅ₗ2240 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2241: 路径 (12, 11, 10, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2241 : Fin 3 → Fin 1
s₄₅ₗ2241 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2242: 路径 (12, 11, 10, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2242 : Fin 3 → Fin 1
s₄₅ₗ2242 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2243: 路径 (12, 11, 10, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2243 : Fin 1 → Fin 1
s₄₅ₗ2243 = (λ { fzero → fzero })

--   叶 2244: 路径 (12, 11, 10, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2244 : Fin 1 → Fin 1
s₄₅ₗ2244 = (λ { fzero → fzero })

--   叶 2245: 路径 (12, 11, 10, 8, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2245 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2245 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2245 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2245 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2245 fzero fzero = refl
orth₄₅ₗ2245 fzero (fsuc fzero) = refl
orth₄₅ₗ2245 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2245 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2245 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2245 = line-bound≡ B₄₅ A₄₅ₗ2245 9 refl

--   叶 2246: 路径 (12, 11, 10, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2246 : Fin 3 → Fin 1
s₄₅ₗ2246 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2247: 路径 (12, 11, 10, 8, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2247 : Fin 3 → Fin 1
s₄₅ₗ2247 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2248: 路径 (12, 11, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2248 : Fin 3 → Fin 1
s₄₅ₗ2248 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2249: 路径 (12, 11, 10, 8, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2249 : Fin 3 → Fin 1
s₄₅ₗ2249 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2250: 路径 (12, 11, 10, 8, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2250 : Fin 1 → Fin 1
s₄₅ₗ2250 = (λ { fzero → fzero })

--   叶 2251: 路径 (12, 11, 10, 8, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2251 : Fin 1 → Fin 1
s₄₅ₗ2251 = (λ { fzero → fzero })

--   叶 2252: 路径 (12, 11, 10, 8, 5, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2252 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2252 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2252 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2252 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2252 fzero fzero = refl
orth₄₅ₗ2252 fzero (fsuc fzero) = refl
orth₄₅ₗ2252 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2252 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2252 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2252 = line-bound≡ B₄₅ A₄₅ₗ2252 9 refl

--   叶 2253: 路径 (12, 11, 10, 8, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2253 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2253 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2253 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2253 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2253 fzero fzero = refl
orth₄₅ₗ2253 fzero (fsuc fzero) = refl
orth₄₅ₗ2253 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2253 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2253 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2253 = line-bound≡ B₄₅ A₄₅ₗ2253 9 refl

--   叶 2254: 路径 (12, 11, 10, 8, 6), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2254 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2254 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ2254 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2254 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2254 fzero fzero = refl
orth₄₅ₗ2254 fzero (fsuc fzero) = refl
orth₄₅ₗ2254 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2254 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2254 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2254 = line-bound≡ B₄₅ A₄₅ₗ2254 9 refl

--   叶 2255: 路径 (12, 11, 10, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2255 : Fin 3 → Fin 1
s₄₅ₗ2255 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2256: 路径 (12, 11, 10, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2256 : Fin 3 → Fin 1
s₄₅ₗ2256 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2257: 路径 (12, 11, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2257 : Fin 3 → Fin 1
s₄₅ₗ2257 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2258: 路径 (12, 11, 10, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2258 : Fin 3 → Fin 1
s₄₅ₗ2258 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2259: 路径 (12, 11, 10, 8, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2259 : Fin 1 → Fin 1
s₄₅ₗ2259 = (λ { fzero → fzero })

--   叶 2260: 路径 (12, 11, 10, 8, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2260 : Fin 1 → Fin 1
s₄₅ₗ2260 = (λ { fzero → fzero })

--   叶 2261: 路径 (12, 11, 10, 8, 7, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2261 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2261 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2261 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2261 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2261 fzero fzero = refl
orth₄₅ₗ2261 fzero (fsuc fzero) = refl
orth₄₅ₗ2261 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2261 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2261 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2261 = line-bound≡ B₄₅ A₄₅ₗ2261 9 refl

--   叶 2262: 路径 (12, 11, 10, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2262 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2262 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2262 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2262 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2262 fzero fzero = refl
orth₄₅ₗ2262 fzero (fsuc fzero) = refl
orth₄₅ₗ2262 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2262 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2262 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2262 = line-bound≡ B₄₅ A₄₅ₗ2262 9 refl

--   叶 2263: 路径 (12, 11, 10, 8, 7, 6), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2263 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2263 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ2263 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2263 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2263 fzero fzero = refl
orth₄₅ₗ2263 fzero (fsuc fzero) = refl
orth₄₅ₗ2263 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2263 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2263 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2263 = line-bound≡ B₄₅ A₄₅ₗ2263 9 refl

--   叶 2264: 路径 (12, 11, 10, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2264 : Fin 2 → Fin 1
s₄₅ₗ2264 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2265: 路径 (12, 11, 10, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2265 : Fin 2 → Fin 1
s₄₅ₗ2265 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2266: 路径 (12, 11, 10, 9, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2266 : Fin 3 → Fin 1
s₄₅ₗ2266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2267: 路径 (12, 11, 10, 9, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2267 : Fin 3 → Fin 1
s₄₅ₗ2267 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2268: 路径 (12, 11, 10, 9, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2268 : Fin 3 → Fin 1
s₄₅ₗ2268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2269: 路径 (12, 11, 10, 9, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2269 : Fin 3 → Fin 1
s₄₅ₗ2269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2270: 路径 (12, 11, 10, 9, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2270 : Fin 1 → Fin 1
s₄₅ₗ2270 = (λ { fzero → fzero })

--   叶 2271: 路径 (12, 11, 10, 9, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2271 : Fin 1 → Fin 1
s₄₅ₗ2271 = (λ { fzero → fzero })

--   叶 2272: 路径 (12, 11, 10, 9, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2272 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2272 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2272 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2272 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2272 fzero fzero = refl
orth₄₅ₗ2272 fzero (fsuc fzero) = refl
orth₄₅ₗ2272 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2272 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2272 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2272 = line-bound≡ B₄₅ A₄₅ₗ2272 9 refl

--   叶 2273: 路径 (12, 11, 10, 9, 5), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2273 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2273 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ2273 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2273 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2273 fzero fzero = refl
orth₄₅ₗ2273 fzero (fsuc fzero) = refl
orth₄₅ₗ2273 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2273 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2273 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2273 = line-bound≡ B₄₅ A₄₅ₗ2273 9 refl

--   叶 2274: 路径 (12, 11, 10, 9, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2274 : Fin 3 → Fin 1
s₄₅ₗ2274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2275: 路径 (12, 11, 10, 9, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2275 : Fin 3 → Fin 1
s₄₅ₗ2275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2276: 路径 (12, 11, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2276 : Fin 3 → Fin 1
s₄₅ₗ2276 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2277: 路径 (12, 11, 10, 9, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2277 : Fin 3 → Fin 1
s₄₅ₗ2277 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2278: 路径 (12, 11, 10, 9, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2278 : Fin 1 → Fin 1
s₄₅ₗ2278 = (λ { fzero → fzero })

--   叶 2279: 路径 (12, 11, 10, 9, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2279 : Fin 1 → Fin 1
s₄₅ₗ2279 = (λ { fzero → fzero })

--   叶 2280: 路径 (12, 11, 10, 9, 6, 4), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2280 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2280 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2280 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2280 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2280 fzero fzero = refl
orth₄₅ₗ2280 fzero (fsuc fzero) = refl
orth₄₅ₗ2280 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2280 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2280 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2280 = line-bound≡ B₄₅ A₄₅ₗ2280 9 refl

--   叶 2281: 路径 (12, 11, 10, 9, 6, 5), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2281 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2281 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ2281 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2281 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2281 fzero fzero = refl
orth₄₅ₗ2281 fzero (fsuc fzero) = refl
orth₄₅ₗ2281 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2281 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2281 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2281 = line-bound≡ B₄₅ A₄₅ₗ2281 9 refl

--   叶 2282: 路径 (12, 11, 10, 9, 6, 6), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2282 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2282 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ2282 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2282 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2282 fzero fzero = refl
orth₄₅ₗ2282 fzero (fsuc fzero) = refl
orth₄₅ₗ2282 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2282 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2282 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2282 = line-bound≡ B₄₅ A₄₅ₗ2282 9 refl

--   叶 2283: 路径 (12, 11, 10, 9, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2283 : Fin 3 → Fin 1
s₄₅ₗ2283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2284: 路径 (12, 11, 10, 9, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2284 : Fin 3 → Fin 1
s₄₅ₗ2284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2285: 路径 (12, 11, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2285 : Fin 3 → Fin 1
s₄₅ₗ2285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2286: 路径 (12, 11, 10, 9, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2286 : Fin 3 → Fin 1
s₄₅ₗ2286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2287: 路径 (12, 11, 10, 9, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2287 : Fin 1 → Fin 1
s₄₅ₗ2287 = (λ { fzero → fzero })

--   叶 2288: 路径 (12, 11, 10, 9, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2288 : Fin 1 → Fin 1
s₄₅ₗ2288 = (λ { fzero → fzero })

--   叶 2289: 路径 (12, 11, 10, 9, 7, 4), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2289 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2289 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2289 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2289 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2289 fzero fzero = refl
orth₄₅ₗ2289 fzero (fsuc fzero) = refl
orth₄₅ₗ2289 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2289 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2289 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2289 = line-bound≡ B₄₅ A₄₅ₗ2289 9 refl

--   叶 2290: 路径 (12, 11, 10, 9, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2290 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2290 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2290 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2290 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2290 fzero fzero = refl
orth₄₅ₗ2290 fzero (fsuc fzero) = refl
orth₄₅ₗ2290 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2290 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2290 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2290 = line-bound≡ B₄₅ A₄₅ₗ2290 9 refl

--   叶 2291: 路径 (12, 11, 10, 9, 7, 6), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2291 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2291 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2291 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2291 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2291 fzero fzero = refl
orth₄₅ₗ2291 fzero (fsuc fzero) = refl
orth₄₅ₗ2291 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2291 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2291 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2291 = line-bound≡ B₄₅ A₄₅ₗ2291 9 refl

--   叶 2292: 路径 (12, 11, 10, 9, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2292 : Fin 2 → Fin 1
s₄₅ₗ2292 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2293: 路径 (12, 11, 10, 9, 8, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2293 : Fin 3 → Fin 1
s₄₅ₗ2293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2294: 路径 (12, 11, 10, 9, 8, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2294 : Fin 3 → Fin 1
s₄₅ₗ2294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2295: 路径 (12, 11, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2295 : Fin 3 → Fin 1
s₄₅ₗ2295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2296: 路径 (12, 11, 10, 9, 8, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2296 : Fin 3 → Fin 1
s₄₅ₗ2296 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2297: 路径 (12, 11, 10, 9, 8, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2297 : Fin 1 → Fin 1
s₄₅ₗ2297 = (λ { fzero → fzero })

--   叶 2298: 路径 (12, 11, 10, 9, 8, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2298 : Fin 1 → Fin 1
s₄₅ₗ2298 = (λ { fzero → fzero })

--   叶 2299: 路径 (12, 11, 10, 9, 8, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2299 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2299 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ2299 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2299 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2299 fzero fzero = refl
orth₄₅ₗ2299 fzero (fsuc fzero) = refl
orth₄₅ₗ2299 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2299 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2299 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2299 = line-bound≡ B₄₅ A₄₅ₗ2299 9 refl

--   叶 2300: 路径 (12, 11, 10, 9, 8, 5), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2300 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2300 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ2300 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2300 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ2300 fzero fzero = refl
orth₄₅ₗ2300 fzero (fsuc fzero) = refl
orth₄₅ₗ2300 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2300 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2300 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2300 = line-bound≡ B₄₅ A₄₅ₗ2300 9 refl

--   叶 2301: 路径 (12, 11, 10, 9, 8, 6), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2301 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2301 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ2301 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2301 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2301 fzero fzero = refl
orth₄₅ₗ2301 fzero (fsuc fzero) = refl
orth₄₅ₗ2301 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2301 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2301 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2301 = line-bound≡ B₄₅ A₄₅ₗ2301 9 refl

--   叶 2302: 路径 (12, 11, 10, 9, 8, 7, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2302 : Fin 3 → Fin 1
s₄₅ₗ2302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2303: 路径 (12, 11, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2303 : Fin 3 → Fin 1
s₄₅ₗ2303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2304: 路径 (12, 11, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2304 : Fin 3 → Fin 1
s₄₅ₗ2304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2305: 路径 (12, 11, 10, 9, 8, 7, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2305 : Fin 3 → Fin 1
s₄₅ₗ2305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2306: 路径 (12, 11, 10, 9, 8, 7, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2306 : Fin 1 → Fin 1
s₄₅ₗ2306 = (λ { fzero → fzero })

--   叶 2307: 路径 (12, 11, 10, 9, 8, 7, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ2307 : Fin 1 → Fin 1
s₄₅ₗ2307 = (λ { fzero → fzero })

--   叶 2308: 路径 (12, 11, 10, 9, 8, 7, 4), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2308 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2308 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ2308 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2308 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ2308 fzero fzero = refl
orth₄₅ₗ2308 fzero (fsuc fzero) = refl
orth₄₅ₗ2308 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2308 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2308 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2308 = line-bound≡ B₄₅ A₄₅ₗ2308 9 refl

--   叶 2309: 路径 (12, 11, 10, 9, 8, 7, 5), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2309 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2309 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ2309 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2309 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2309 fzero fzero = refl
orth₄₅ₗ2309 fzero (fsuc fzero) = refl
orth₄₅ₗ2309 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2309 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2309 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2309 = line-bound≡ B₄₅ A₄₅ₗ2309 9 refl

--   叶 2310: 路径 (12, 11, 10, 9, 8, 7, 6), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ2310 : Fin 1 → Fin 3 → Trit
A₄₅ₗ2310 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ2310 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ2310 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2310 fzero fzero = refl
orth₄₅ₗ2310 fzero (fsuc fzero) = refl
orth₄₅ₗ2310 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ2310 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ2310 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ2310 = line-bound≡ B₄₅ A₄₅ₗ2310 9 refl

--   叶 2311: 路径 (12, 11, 10, 9, 8, 7, 7), 选格 [5, 6], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2311 : Fin 2 → Fin 1
s₄₅ₗ2311 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2312: 路径 (12, 11, 10, 9, 8, 8), 选格 [4, 5], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2312 : Fin 2 → Fin 1
s₄₅ₗ2312 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2313: 路径 (12, 11, 10, 9, 9), 选格 [3, 4], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ2313 : Fin 2 → Fin 1
s₄₅ₗ2313 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2314: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₅ₗ2314 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₅ₚ10 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2314 fzero fzero = refl
orth₄₅ₗ2314 fzero (fsuc fzero) = refl
orth₄₅ₗ2314 (fsuc fzero) fzero = refl
orth₄₅ₗ2314 (fsuc fzero) (fsuc fzero) = refl

--   叶 2315: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₄₅ₗ2315 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₅ₚ11 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2315 fzero fzero = refl
orth₄₅ₗ2315 fzero (fsuc fzero) = refl
orth₄₅ₗ2315 (fsuc fzero) fzero = refl
orth₄₅ₗ2315 (fsuc fzero) (fsuc fzero) = refl

--   叶 2316: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 14（backtracking, 10）
orth₄₅ₗ2316 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₅ₚ12 c k) ⊗ (ω₄₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ2316 fzero fzero = refl
orth₄₅ₗ2316 fzero (fsuc fzero) = refl
orth₄₅ₗ2316 (fsuc fzero) fzero = refl
orth₄₅ₗ2316 (fsuc fzero) (fsuc fzero) = refl

sub₄₅k₂t₀ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))
sub₄₅k₂t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₄₅ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₅ₗ2316 10 hyp₄₅ₚ12 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₄₅ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₅ₗ2315 10 hyp₄₅ₚ11 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 2 2 A₄₅ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₅ₗ2314 10 hyp₄₅ₚ10 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2313 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2312 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2311 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₄₅ₗ2310 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2310 9 hyp₄₅ₗ2310 ≤-refl
                    , leaf 1 3 A₄₅ₗ2309 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2309 9 hyp₄₅ₗ2309 ≤-refl
                    , leaf 1 3 A₄₅ₗ2308 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2308 9 hyp₄₅ₗ2308 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2307 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2306 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₄₅ₗ2301 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2301 9 hyp₄₅ₗ2301 ≤-refl
                 , leaf 1 3 A₄₅ₗ2300 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2300 9 hyp₄₅ₗ2300 ≤-refl
                 , leaf 1 3 A₄₅ₗ2299 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2299 9 hyp₄₅ₗ2299 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2298 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2297 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2296 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2292 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₄₅ₗ2291 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2291 9 hyp₄₅ₗ2291 ≤-refl
                 , leaf 1 3 A₄₅ₗ2290 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2290 9 hyp₄₅ₗ2290 ≤-refl
                 , leaf 1 3 A₄₅ₗ2289 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2289 9 hyp₄₅ₗ2289 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2288 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2287 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2282 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2282 9 hyp₄₅ₗ2282 ≤-refl
                 , leaf 1 3 A₄₅ₗ2281 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2281 9 hyp₄₅ₗ2281 ≤-refl
                 , leaf 1 3 A₄₅ₗ2280 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2280 9 hyp₄₅ₗ2280 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2279 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2278 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2277 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2276 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ2273 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2273 9 hyp₄₅ₗ2273 ≤-refl
              , leaf 1 3 A₄₅ₗ2272 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2272 9 hyp₄₅ₗ2272 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2271 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2270 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2267 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2265 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2264 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₄₅ₗ2263 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2263 9 hyp₄₅ₗ2263 ≤-refl
                 , leaf 1 3 A₄₅ₗ2262 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2262 9 hyp₄₅ₗ2262 ≤-refl
                 , leaf 1 3 A₄₅ₗ2261 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2261 9 hyp₄₅ₗ2261 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2260 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2259 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2258 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2257 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2256 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2255 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ2254 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2254 9 hyp₄₅ₗ2254 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2253 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2253 9 hyp₄₅ₗ2253 ≤-refl
                 , leaf 1 3 A₄₅ₗ2252 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2252 9 hyp₄₅ₗ2252 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2251 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2250 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2249 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2248 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2247 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2246 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ2245 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2245 9 hyp₄₅ₗ2245 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2244 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2243 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2242 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2241 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2240 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2238 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ2237 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2237 9 hyp₄₅ₗ2237 ≤-refl
              , leaf 1 3 A₄₅ₗ2236 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2236 9 hyp₄₅ₗ2236 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2235 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2235 9 hyp₄₅ₗ2235 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2234 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2233 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2228 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2227 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2222 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2222 9 hyp₄₅ₗ2222 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2221 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2221 9 hyp₄₅ₗ2221 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₄₅ₗ2220 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2220 9 hyp₄₅ₗ2220 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2219 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2218 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2217 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2216 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2213 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2212 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2210 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2207 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2207 9 hyp₄₅ₗ2207 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2206 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2205 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2200 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2199 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2197 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2195 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2194 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2194 9 hyp₄₅ₗ2194 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2193 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2193 9 hyp₄₅ₗ2193 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2192 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2191 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2186 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2185 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2180 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2180 9 hyp₄₅ₗ2180 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2179 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2178 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2173 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2172 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2165 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₄₅ₗ2164 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2164 9 hyp₄₅ₗ2164 ≤-refl
                 , leaf 1 3 A₄₅ₗ2163 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2163 9 hyp₄₅ₗ2163 ≤-refl
                 , leaf 1 3 A₄₅ₗ2162 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2162 9 hyp₄₅ₗ2162 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2161 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2160 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2156 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2155 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2155 9 hyp₄₅ₗ2155 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₄₅ₗ2154 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2154 9 hyp₄₅ₗ2154 ≤-refl
                    , leaf 1 3 A₄₅ₗ2153 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2153 9 hyp₄₅ₗ2153 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2152 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2151 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2148 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₄₅ₗ2146 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2146 9 hyp₄₅ₗ2146 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2145 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2144 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2139 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2139 9 hyp₄₅ₗ2139 ≤-refl
                 , leaf 1 3 A₄₅ₗ2138 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2138 9 hyp₄₅ₗ2138 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2137 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2136 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ2131 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2131 9 hyp₄₅ₗ2131 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2130 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2129 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2126 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2124 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ2123 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2123 9 hyp₄₅ₗ2123 ≤-refl
              , leaf 1 3 A₄₅ₗ2122 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2122 9 hyp₄₅ₗ2122 ≤-refl
              , leaf 1 3 A₄₅ₗ2121 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2121 9 hyp₄₅ₗ2121 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2120 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2119 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2115 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2114 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2114 9 hyp₄₅ₗ2114 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2113 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2113 9 hyp₄₅ₗ2113 ≤-refl
                 , leaf 1 3 A₄₅ₗ2112 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2112 9 hyp₄₅ₗ2112 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2111 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2110 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2106 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ2105 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2105 9 hyp₄₅ₗ2105 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2104 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2103 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2099 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2098 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2098 9 hyp₄₅ₗ2098 ≤-refl
              , leaf 1 3 A₄₅ₗ2097 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2097 9 hyp₄₅ₗ2097 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2096 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2095 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2094 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2093 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2092 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2091 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ2090 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2090 9 hyp₄₅ₗ2090 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2089 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2088 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2087 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2086 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2085 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2084 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2083 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2082 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ2081 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2081 9 hyp₄₅ₗ2081 ≤-refl
              , leaf 1 3 A₄₅ₗ2080 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2080 9 hyp₄₅ₗ2080 ≤-refl
              , leaf 1 3 A₄₅ₗ2079 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2079 9 hyp₄₅ₗ2079 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2078 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2077 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2076 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2075 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2074 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2073 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2072 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2072 9 hyp₄₅ₗ2072 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2071 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2071 9 hyp₄₅ₗ2071 ≤-refl
                 , leaf 1 3 A₄₅ₗ2070 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2070 9 hyp₄₅ₗ2070 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2069 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2068 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2067 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2066 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2065 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2064 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ2063 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2063 9 hyp₄₅ₗ2063 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2062 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2061 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2060 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2059 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2058 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2057 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2056 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2056 9 hyp₄₅ₗ2056 ≤-refl
              , leaf 1 3 A₄₅ₗ2055 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2055 9 hyp₄₅ₗ2055 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2054 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2053 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2052 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2051 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2050 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2049 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ2048 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2048 9 hyp₄₅ₗ2048 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2047 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2046 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2045 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2044 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2043 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2042 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ2041 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₄₅ₗ2040 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2040 9 hyp₄₅ₗ2040 ≤-refl
           , leaf 1 3 A₄₅ₗ2039 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2039 9 hyp₄₅ₗ2039 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2038 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2038 9 hyp₄₅ₗ2038 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2037 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2036 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2035 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2034 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2033 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2032 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2031 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2030 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2029 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2028 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2027 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2026 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ2025 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2025 9 hyp₄₅ₗ2025 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2024 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2024 9 hyp₄₅ₗ2024 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ2023 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2023 9 hyp₄₅ₗ2023 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2022 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2021 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2020 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2019 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2018 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2017 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2016 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2015 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2014 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2013 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2012 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2011 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ2010 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ2010 9 hyp₄₅ₗ2010 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2009 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2008 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2007 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2006 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2005 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2004 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2003 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ2002 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2001 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2000 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1999 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1998 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1997 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1997 9 hyp₄₅ₗ1997 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1996 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1996 9 hyp₄₅ₗ1996 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1995 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1994 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1993 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1992 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1991 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1990 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1989 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1988 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1987 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1986 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1985 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1984 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1983 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1983 9 hyp₄₅ₗ1983 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1982 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1981 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1980 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1979 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1978 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1977 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1976 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1975 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1974 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1973 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1972 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1971 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₄₅ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₅ₗ1970 10 hyp₄₅ₚ10 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1969 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1968 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1967 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₄₅ₗ1966 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1966 9 hyp₄₅ₗ1966 ≤-refl
                 , leaf 1 3 A₄₅ₗ1965 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1965 9 hyp₄₅ₗ1965 ≤-refl
                 , leaf 1 3 A₄₅ₗ1964 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1964 9 hyp₄₅ₗ1964 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1963 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1962 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1961 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1960 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1959 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1958 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ1957 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1957 9 hyp₄₅ₗ1957 ≤-refl
              , leaf 1 3 A₄₅ₗ1956 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1956 9 hyp₄₅ₗ1956 ≤-refl
              , leaf 1 3 A₄₅ₗ1955 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1955 9 hyp₄₅ₗ1955 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1954 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1953 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1952 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1951 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1950 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1949 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1948 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1947 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1947 9 hyp₄₅ₗ1947 ≤-refl
                 , leaf 1 3 A₄₅ₗ1946 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1946 9 hyp₄₅ₗ1946 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₄₅ₗ1945 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1945 9 hyp₄₅ₗ1945 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1944 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1943 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1942 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1941 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1940 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1939 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1938 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1937 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1936 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1935 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1934 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1933 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ1932 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1932 9 hyp₄₅ₗ1932 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1931 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1931 9 hyp₄₅ₗ1931 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1930 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1929 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1928 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1927 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1926 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1925 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1924 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1923 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1922 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1921 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1920 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1919 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1918 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1918 9 hyp₄₅ₗ1918 ≤-refl
              , leaf 1 3 A₄₅ₗ1917 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1917 9 hyp₄₅ₗ1917 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1916 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1916 9 hyp₄₅ₗ1916 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1915 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1914 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1913 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1912 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1911 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1910 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1909 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1908 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1907 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1906 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1905 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1904 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1903 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1903 9 hyp₄₅ₗ1903 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1902 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1902 9 hyp₄₅ₗ1902 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1901 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1900 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1899 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1898 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1897 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1896 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1895 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1894 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1893 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1892 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1891 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1890 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1889 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1888 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ1887 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1887 9 hyp₄₅ₗ1887 ≤-refl
              , leaf 1 3 A₄₅ₗ1886 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1886 9 hyp₄₅ₗ1886 ≤-refl
              , leaf 1 3 A₄₅ₗ1885 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1885 9 hyp₄₅ₗ1885 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1884 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1883 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1882 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1881 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1880 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1879 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1878 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1878 9 hyp₄₅ₗ1878 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1877 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1877 9 hyp₄₅ₗ1877 ≤-refl
              , leaf 1 3 A₄₅ₗ1876 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1876 9 hyp₄₅ₗ1876 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1875 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1874 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1873 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1872 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1871 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1870 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1869 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1869 9 hyp₄₅ₗ1869 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1868 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1867 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1866 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1865 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1864 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1863 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1862 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1861 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1861 9 hyp₄₅ₗ1861 ≤-refl
              , leaf 1 3 A₄₅ₗ1860 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1860 9 hyp₄₅ₗ1860 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1859 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1859 9 hyp₄₅ₗ1859 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1858 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1857 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1856 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1855 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1854 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1853 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1852 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1851 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1850 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1849 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1848 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1847 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1846 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1846 9 hyp₄₅ₗ1846 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1845 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1845 9 hyp₄₅ₗ1845 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1844 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1843 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1842 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1841 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1840 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1839 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1838 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1837 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1836 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1835 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1834 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1833 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1832 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1832 9 hyp₄₅ₗ1832 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1831 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1831 9 hyp₄₅ₗ1831 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1830 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1830 9 hyp₄₅ₗ1830 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1829 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1828 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1827 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1826 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1825 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1824 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1823 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1822 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1821 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1820 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1819 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1818 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1817 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1817 9 hyp₄₅ₗ1817 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1816 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1815 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1814 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1813 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1812 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1811 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1810 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1809 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1808 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1807 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1806 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1805 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1804 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1804 9 hyp₄₅ₗ1804 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1803 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1803 9 hyp₄₅ₗ1803 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1802 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1801 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1800 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1799 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1798 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1797 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1796 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1795 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1794 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1793 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1792 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1791 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1790 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1790 9 hyp₄₅ₗ1790 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1789 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1788 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1787 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1786 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1785 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1784 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1783 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1782 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1781 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1780 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1779 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1778 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1777 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1776 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1775 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1774 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1774 9 hyp₄₅ₗ1774 ≤-refl
                 , leaf 1 3 A₄₅ₗ1773 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1773 9 hyp₄₅ₗ1773 ≤-refl
                 , leaf 1 3 A₄₅ₗ1772 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1772 9 hyp₄₅ₗ1772 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1771 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1770 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1769 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1768 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1767 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1766 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ1765 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1765 9 hyp₄₅ₗ1765 ≤-refl
              , leaf 1 3 A₄₅ₗ1764 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1764 9 hyp₄₅ₗ1764 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1763 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1762 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1761 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1760 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1759 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1758 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1757 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1757 9 hyp₄₅ₗ1757 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1756 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1756 9 hyp₄₅ₗ1756 ≤-refl
                 , leaf 1 3 A₄₅ₗ1755 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1755 9 hyp₄₅ₗ1755 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1754 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1753 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1752 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1751 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1750 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1749 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ1748 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1748 9 hyp₄₅ₗ1748 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1747 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1746 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1745 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1744 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1743 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1742 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1741 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1741 9 hyp₄₅ₗ1741 ≤-refl
              , leaf 1 3 A₄₅ₗ1740 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1740 9 hyp₄₅ₗ1740 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1739 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1738 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1737 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1736 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1735 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1733 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1733 9 hyp₄₅ₗ1733 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1732 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1731 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1730 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1729 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1728 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1727 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1726 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1725 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1725 9 hyp₄₅ₗ1725 ≤-refl
              , leaf 1 3 A₄₅ₗ1724 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1724 9 hyp₄₅ₗ1724 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1723 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1723 9 hyp₄₅ₗ1723 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1722 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1721 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1720 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1719 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1718 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1717 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1716 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1715 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1714 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1713 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1712 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1710 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1710 9 hyp₄₅ₗ1710 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1709 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1709 9 hyp₄₅ₗ1709 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1708 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1707 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1706 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1705 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1704 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1702 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1701 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1700 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1699 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1698 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1697 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ6 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1696 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1695 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1695 9 hyp₄₅ₗ1695 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₄₅ₗ1694 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1694 9 hyp₄₅ₗ1694 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1693 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1692 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 6 A₄₅ₗ1691 (M₄₅ₗ1691) (M₄₅ₗ1691-inj) orth₄₅ₗ1691 6 hyp₄₅ₗ1691 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1690 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1689 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1688 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1687 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₄₅ₗ1686 (M₄₅ₗ1686) (M₄₅ₗ1686-inj) orth₄₅ₗ1686 6 hyp₄₅ₗ1686 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1685 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1684 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1683 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1683 9 hyp₄₅ₗ1683 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1682 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1681 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₄₅ₗ1680 (M₄₅ₗ1680) (M₄₅ₗ1680-inj) orth₄₅ₗ1680 6 hyp₄₅ₗ1680 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1679 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1677 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1676 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 6 A₄₅ₗ1675 (M₄₅ₗ1675) (M₄₅ₗ1675-inj) orth₄₅ₗ1675 6 hyp₄₅ₗ1675 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1674 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1673 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1672 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1672 9 hyp₄₅ₗ1672 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1671 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1671 9 hyp₄₅ₗ1671 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1670 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1669 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1668 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1667 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1666 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1665 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1664 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1663 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1662 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1660 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1658 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1658 9 hyp₄₅ₗ1658 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1657 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1656 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1655 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1652 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1651 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1650 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1649 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1647 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1645 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1645 9 hyp₄₅ₗ1645 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1644 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1644 9 hyp₄₅ₗ1644 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1643 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1642 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1641 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1640 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1639 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1638 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1637 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1636 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1635 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1632 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1631 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1631 9 hyp₄₅ₗ1631 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1630 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1629 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1628 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1627 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1626 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1624 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1623 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1622 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1621 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1620 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1618 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1617 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1616 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1616 9 hyp₄₅ₗ1616 ≤-refl
              , leaf 1 3 A₄₅ₗ1615 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1615 9 hyp₄₅ₗ1615 ≤-refl
              , leaf 1 3 A₄₅ₗ1614 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1614 9 hyp₄₅ₗ1614 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1613 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1612 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1610 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1609 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1608 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1607 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1607 9 hyp₄₅ₗ1607 ≤-refl
           , leaf 1 3 A₄₅ₗ1606 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1606 9 hyp₄₅ₗ1606 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1605 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1604 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1603 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1602 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1600 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1599 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1599 9 hyp₄₅ₗ1599 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1598 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1598 9 hyp₄₅ₗ1598 ≤-refl
              , leaf 1 3 A₄₅ₗ1597 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1597 9 hyp₄₅ₗ1597 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1596 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1595 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1591 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1590 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1590 9 hyp₄₅ₗ1590 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1589 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1588 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1585 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1584 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1583 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1583 9 hyp₄₅ₗ1583 ≤-refl
           , leaf 1 3 A₄₅ₗ1582 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1582 9 hyp₄₅ₗ1582 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1581 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1580 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1578 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1577 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1576 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₄₅ₗ1575 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1575 9 hyp₄₅ₗ1575 ≤-refl
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1574 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1573 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1572 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1570 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1568 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1567 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1567 9 hyp₄₅ₗ1567 ≤-refl
           , leaf 1 3 A₄₅ₗ1566 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1566 9 hyp₄₅ₗ1566 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1565 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1565 9 hyp₄₅ₗ1565 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1564 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1563 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1561 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1558 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1557 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1556 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1554 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1553 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₄₅ₗ1552 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1552 9 hyp₄₅ₗ1552 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1551 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1551 9 hyp₄₅ₗ1551 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1550 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1549 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1548 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1545 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1544 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1543 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1540 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1539 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ6 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1537 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1537 9 hyp₄₅ₗ1537 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1536 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1536 9 hyp₄₅ₗ1536 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1535 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1534 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1533 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1531 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1529 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1528 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1526 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1525 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1523 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1523 9 hyp₄₅ₗ1523 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1522 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1521 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1520 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1519 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1516 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1515 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1514 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1513 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1512 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1510 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1510 9 hyp₄₅ₗ1510 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1509 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1509 9 hyp₄₅ₗ1509 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1508 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1507 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1506 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1502 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1501 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1498 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1496 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1496 9 hyp₄₅ₗ1496 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1495 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1494 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1492 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1489 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1488 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1486 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1485 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1484 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ1483 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1483 9 hyp₄₅ₗ1483 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1482 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1482 9 hyp₄₅ₗ1482 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1481 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1480 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1478 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1475 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1474 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1472 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1471 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1470 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ1469 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1469 9 hyp₄₅ₗ1469 ≤-refl
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1468 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1467 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1465 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1464 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1463 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1462 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1461 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1457 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

