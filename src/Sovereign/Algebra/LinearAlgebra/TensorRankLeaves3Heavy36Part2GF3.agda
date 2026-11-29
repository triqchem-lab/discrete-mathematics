{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36Part2GF3
-- M55 重条目分册 36 的树的第 2 部分（973 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy36DataGF3; 主模块 TensorRankLeaves3Heavy36GF3 把各部分接回去并给出 V₃₆-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36Part2GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₁; V₁₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36DataGF3

--------------------------------------------------------------------------------
-- 树的第 2 部分: 973 片叶子, 1 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (12), 973 片叶子
--   叶 1690: 路径 (12, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1690 : Fin 3 → Fin 1
s₃₆ₗ1690 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1691: 路径 (12, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1691 : Fin 3 → Fin 1
s₃₆ₗ1691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1692: 路径 (12, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1692 : Fin 3 → Fin 1
s₃₆ₗ1692 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1693: 路径 (12, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1693 : Fin 3 → Fin 1
s₃₆ₗ1693 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1694: 路径 (12, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1694 : Fin 3 → Fin 1
s₃₆ₗ1694 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1695: 路径 (12, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1695 : Fin 3 → Fin 1
s₃₆ₗ1695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1696: 路径 (12, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1696 : Fin 3 → Fin 1
s₃₆ₗ1696 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1697: 路径 (12, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1697 : Fin 3 → Fin 1
s₃₆ₗ1697 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1698: 路径 (12, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1698 : Fin 2 → Fin 1
s₃₆ₗ1698 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1699: 路径 (12, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1699 : Fin 3 → Fin 1
s₃₆ₗ1699 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1700: 路径 (12, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1700 : Fin 3 → Fin 1
s₃₆ₗ1700 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1701: 路径 (12, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1701 : Fin 3 → Fin 1
s₃₆ₗ1701 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1702: 路径 (12, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1702 : Fin 3 → Fin 1
s₃₆ₗ1702 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1703: 路径 (12, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1703 : Fin 3 → Fin 1
s₃₆ₗ1703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1704: 路径 (12, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1704 : Fin 3 → Fin 1
s₃₆ₗ1704 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1705: 路径 (12, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1705 : Fin 3 → Fin 1
s₃₆ₗ1705 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1706: 路径 (12, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1706 : Fin 3 → Fin 1
s₃₆ₗ1706 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1707: 路径 (12, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1707 : Fin 2 → Fin 1
s₃₆ₗ1707 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1708: 路径 (12, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1708 : Fin 2 → Fin 1
s₃₆ₗ1708 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1709: 路径 (12, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1709 : Fin 3 → Fin 1
s₃₆ₗ1709 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1710: 路径 (12, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1710 : Fin 3 → Fin 1
s₃₆ₗ1710 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1711: 路径 (12, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1711 : Fin 3 → Fin 1
s₃₆ₗ1711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1712: 路径 (12, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1712 : Fin 3 → Fin 1
s₃₆ₗ1712 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1713: 路径 (12, 4, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1713 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1713 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1713 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1713 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1713 fzero fzero = refl
orth₃₆ₗ1713 fzero (fsuc fzero) = refl
orth₃₆ₗ1713 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1713 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1713 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1713 = line-bound≡ B₃₆ A₃₆ₗ1713 9 refl

--   叶 1714: 路径 (12, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1714 : Fin 3 → Fin 1
s₃₆ₗ1714 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1715: 路径 (12, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1715 : Fin 3 → Fin 1
s₃₆ₗ1715 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1716: 路径 (12, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1716 : Fin 3 → Fin 1
s₃₆ₗ1716 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1717: 路径 (12, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1717 : Fin 3 → Fin 1
s₃₆ₗ1717 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1718: 路径 (12, 4, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1718 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1718 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1718 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1718 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1718 fzero fzero = refl
orth₃₆ₗ1718 fzero (fsuc fzero) = refl
orth₃₆ₗ1718 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1718 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1718 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1718 = line-bound≡ B₃₆ A₃₆ₗ1718 9 refl

--   叶 1719: 路径 (12, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1719 : Fin 2 → Fin 1
s₃₆ₗ1719 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1720: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1720 : Fin 2 → Fin 1
s₃₆ₗ1720 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1721: 路径 (12, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1721 : Fin 3 → Fin 1
s₃₆ₗ1721 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1722: 路径 (12, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1722 : Fin 3 → Fin 1
s₃₆ₗ1722 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1723: 路径 (12, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1723 : Fin 3 → Fin 1
s₃₆ₗ1723 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1724: 路径 (12, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1724 : Fin 3 → Fin 1
s₃₆ₗ1724 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1725: 路径 (12, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1725 : Fin 3 → Fin 1
s₃₆ₗ1725 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1726: 路径 (12, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1726 : Fin 3 → Fin 1
s₃₆ₗ1726 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1727: 路径 (12, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1727 : Fin 3 → Fin 1
s₃₆ₗ1727 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1728: 路径 (12, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1728 : Fin 3 → Fin 1
s₃₆ₗ1728 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1729: 路径 (12, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1729 : Fin 2 → Fin 1
s₃₆ₗ1729 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1730: 路径 (12, 5, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1730 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1730 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1730 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1730 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1730 fzero fzero = refl
orth₃₆ₗ1730 fzero (fsuc fzero) = refl
orth₃₆ₗ1730 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1730 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1730 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1730 = line-bound≡ B₃₆ A₃₆ₗ1730 9 refl

--   叶 1731: 路径 (12, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1731 : Fin 3 → Fin 1
s₃₆ₗ1731 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1732: 路径 (12, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1732 : Fin 3 → Fin 1
s₃₆ₗ1732 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1733: 路径 (12, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1733 : Fin 3 → Fin 1
s₃₆ₗ1733 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1734: 路径 (12, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1734 : Fin 3 → Fin 1
s₃₆ₗ1734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1735: 路径 (12, 5, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1735 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1735 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1735 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1735 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1735 fzero fzero = refl
orth₃₆ₗ1735 fzero (fsuc fzero) = refl
orth₃₆ₗ1735 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1735 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1735 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1735 = line-bound≡ B₃₆ A₃₆ₗ1735 9 refl

--   叶 1736: 路径 (12, 5, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1736 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1736 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1736 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1736 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1736 fzero fzero = refl
orth₃₆ₗ1736 fzero (fsuc fzero) = refl
orth₃₆ₗ1736 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1736 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1736 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1736 = line-bound≡ B₃₆ A₃₆ₗ1736 9 refl

--   叶 1737: 路径 (12, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1737 : Fin 2 → Fin 1
s₃₆ₗ1737 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1738: 路径 (12, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1738 : Fin 2 → Fin 1
s₃₆ₗ1738 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1739: 路径 (12, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1739 : Fin 3 → Fin 1
s₃₆ₗ1739 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1740: 路径 (12, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1740 : Fin 3 → Fin 1
s₃₆ₗ1740 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1741: 路径 (12, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1741 : Fin 3 → Fin 1
s₃₆ₗ1741 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1742: 路径 (12, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1742 : Fin 3 → Fin 1
s₃₆ₗ1742 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1743: 路径 (12, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1743 : Fin 3 → Fin 1
s₃₆ₗ1743 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1744: 路径 (12, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1744 : Fin 3 → Fin 1
s₃₆ₗ1744 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1745: 路径 (12, 6, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1745 : Fin 3 → Fin 1
s₃₆ₗ1745 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1746: 路径 (12, 6, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1746 : Fin 3 → Fin 1
s₃₆ₗ1746 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1747: 路径 (12, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1747 : Fin 2 → Fin 1
s₃₆ₗ1747 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1748: 路径 (12, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1748 : Fin 3 → Fin 1
s₃₆ₗ1748 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1749: 路径 (12, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1749 : Fin 3 → Fin 1
s₃₆ₗ1749 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1750: 路径 (12, 6, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1750 : Fin 3 → Fin 1
s₃₆ₗ1750 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1751: 路径 (12, 6, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1751 : Fin 3 → Fin 1
s₃₆ₗ1751 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1752: 路径 (12, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1752 : Fin 3 → Fin 1
s₃₆ₗ1752 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1753: 路径 (12, 6, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1753 : Fin 3 → Fin 1
s₃₆ₗ1753 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1754: 路径 (12, 6, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1754 : Fin 3 → Fin 1
s₃₆ₗ1754 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1755: 路径 (12, 6, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1755 : Fin 3 → Fin 1
s₃₆ₗ1755 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1756: 路径 (12, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1756 : Fin 2 → Fin 1
s₃₆ₗ1756 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1757: 路径 (12, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1757 : Fin 2 → Fin 1
s₃₆ₗ1757 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1758: 路径 (12, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1758 : Fin 3 → Fin 1
s₃₆ₗ1758 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1759: 路径 (12, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1759 : Fin 3 → Fin 1
s₃₆ₗ1759 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1760: 路径 (12, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1760 : Fin 3 → Fin 1
s₃₆ₗ1760 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1761: 路径 (12, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1761 : Fin 3 → Fin 1
s₃₆ₗ1761 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1762: 路径 (12, 6, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1762 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1762 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1762 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1762 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1762 fzero fzero = refl
orth₃₆ₗ1762 fzero (fsuc fzero) = refl
orth₃₆ₗ1762 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1762 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1762 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1762 = line-bound≡ B₃₆ A₃₆ₗ1762 9 refl

--   叶 1763: 路径 (12, 6, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1763 : Fin 3 → Fin 1
s₃₆ₗ1763 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1764: 路径 (12, 6, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1764 : Fin 3 → Fin 1
s₃₆ₗ1764 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1765: 路径 (12, 6, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1765 : Fin 3 → Fin 1
s₃₆ₗ1765 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1766: 路径 (12, 6, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1766 : Fin 3 → Fin 1
s₃₆ₗ1766 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1767: 路径 (12, 6, 4, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1767 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1767 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1767 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1767 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1767 fzero fzero = refl
orth₃₆ₗ1767 fzero (fsuc fzero) = refl
orth₃₆ₗ1767 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1767 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1767 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1767 = line-bound≡ B₃₆ A₃₆ₗ1767 9 refl

--   叶 1768: 路径 (12, 6, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1768 : Fin 2 → Fin 1
s₃₆ₗ1768 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1769: 路径 (12, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1769 : Fin 2 → Fin 1
s₃₆ₗ1769 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1770: 路径 (12, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1770 : Fin 3 → Fin 1
s₃₆ₗ1770 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1771: 路径 (12, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1771 : Fin 3 → Fin 1
s₃₆ₗ1771 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1772: 路径 (12, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1772 : Fin 3 → Fin 1
s₃₆ₗ1772 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1773: 路径 (12, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1773 : Fin 3 → Fin 1
s₃₆ₗ1773 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1774: 路径 (12, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1774 : Fin 3 → Fin 1
s₃₆ₗ1774 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1775: 路径 (12, 6, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1775 : Fin 3 → Fin 1
s₃₆ₗ1775 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1776: 路径 (12, 6, 5, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1776 : Fin 3 → Fin 1
s₃₆ₗ1776 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1777: 路径 (12, 6, 5, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1777 : Fin 3 → Fin 1
s₃₆ₗ1777 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1778: 路径 (12, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1778 : Fin 2 → Fin 1
s₃₆ₗ1778 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1779: 路径 (12, 6, 5, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1779 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1779 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1779 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1779 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1779 fzero fzero = refl
orth₃₆ₗ1779 fzero (fsuc fzero) = refl
orth₃₆ₗ1779 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1779 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1779 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1779 = line-bound≡ B₃₆ A₃₆ₗ1779 9 refl

--   叶 1780: 路径 (12, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1780 : Fin 3 → Fin 1
s₃₆ₗ1780 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1781: 路径 (12, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1781 : Fin 3 → Fin 1
s₃₆ₗ1781 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1782: 路径 (12, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1782 : Fin 3 → Fin 1
s₃₆ₗ1782 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1783: 路径 (12, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1783 : Fin 3 → Fin 1
s₃₆ₗ1783 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1784: 路径 (12, 6, 5, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1784 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1784 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1784 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1784 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1784 fzero fzero = refl
orth₃₆ₗ1784 fzero (fsuc fzero) = refl
orth₃₆ₗ1784 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1784 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1784 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1784 = line-bound≡ B₃₆ A₃₆ₗ1784 9 refl

--   叶 1785: 路径 (12, 6, 5, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1785 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1785 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1785 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1785 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1785 fzero fzero = refl
orth₃₆ₗ1785 fzero (fsuc fzero) = refl
orth₃₆ₗ1785 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1785 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1785 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1785 = line-bound≡ B₃₆ A₃₆ₗ1785 9 refl

--   叶 1786: 路径 (12, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1786 : Fin 2 → Fin 1
s₃₆ₗ1786 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1787: 路径 (12, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1787 : Fin 2 → Fin 1
s₃₆ₗ1787 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1788: 路径 (12, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1788 : Fin 2 → Fin 1
s₃₆ₗ1788 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1789: 路径 (12, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1789 : Fin 3 → Fin 1
s₃₆ₗ1789 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1790: 路径 (12, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1790 : Fin 3 → Fin 1
s₃₆ₗ1790 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1791: 路径 (12, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1791 : Fin 3 → Fin 1
s₃₆ₗ1791 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1792: 路径 (12, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1792 : Fin 3 → Fin 1
s₃₆ₗ1792 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1793: 路径 (12, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1793 : Fin 3 → Fin 1
s₃₆ₗ1793 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1794: 路径 (12, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1794 : Fin 3 → Fin 1
s₃₆ₗ1794 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1795: 路径 (12, 7, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1795 : Fin 3 → Fin 1
s₃₆ₗ1795 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1796: 路径 (12, 7, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1796 : Fin 3 → Fin 1
s₃₆ₗ1796 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1797: 路径 (12, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1797 : Fin 2 → Fin 1
s₃₆ₗ1797 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1798: 路径 (12, 7, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1798 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1798 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1798 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1798 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1798 fzero fzero = refl
orth₃₆ₗ1798 fzero (fsuc fzero) = refl
orth₃₆ₗ1798 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1798 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1798 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1798 = line-bound≡ B₃₆ A₃₆ₗ1798 9 refl

--   叶 1799: 路径 (12, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1799 : Fin 3 → Fin 1
s₃₆ₗ1799 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1800: 路径 (12, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1800 : Fin 3 → Fin 1
s₃₆ₗ1800 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1801: 路径 (12, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1801 : Fin 3 → Fin 1
s₃₆ₗ1801 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1802: 路径 (12, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1802 : Fin 3 → Fin 1
s₃₆ₗ1802 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1803: 路径 (12, 7, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1803 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1803 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1803 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1803 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1803 fzero fzero = refl
orth₃₆ₗ1803 fzero (fsuc fzero) = refl
orth₃₆ₗ1803 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1803 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1803 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1803 = line-bound≡ B₃₆ A₃₆ₗ1803 9 refl

--   叶 1804: 路径 (12, 7, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1804 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1804 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1804 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1804 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1804 fzero fzero = refl
orth₃₆ₗ1804 fzero (fsuc fzero) = refl
orth₃₆ₗ1804 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1804 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1804 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1804 = line-bound≡ B₃₆ A₃₆ₗ1804 9 refl

--   叶 1805: 路径 (12, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1805 : Fin 2 → Fin 1
s₃₆ₗ1805 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1806: 路径 (12, 7, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1806 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1806 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1806 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1806 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1806 fzero fzero = refl
orth₃₆ₗ1806 fzero (fsuc fzero) = refl
orth₃₆ₗ1806 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1806 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1806 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1806 = line-bound≡ B₃₆ A₃₆ₗ1806 9 refl

--   叶 1807: 路径 (12, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1807 : Fin 3 → Fin 1
s₃₆ₗ1807 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1808: 路径 (12, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1808 : Fin 3 → Fin 1
s₃₆ₗ1808 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1809: 路径 (12, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1809 : Fin 3 → Fin 1
s₃₆ₗ1809 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1810: 路径 (12, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1810 : Fin 3 → Fin 1
s₃₆ₗ1810 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1811: 路径 (12, 7, 6, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1811 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1811 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1811 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1811 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1811 fzero fzero = refl
orth₃₆ₗ1811 fzero (fsuc fzero) = refl
orth₃₆ₗ1811 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1811 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1811 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1811 = line-bound≡ B₃₆ A₃₆ₗ1811 9 refl

--   叶 1812: 路径 (12, 7, 6, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1812 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1812 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1812 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1812 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1812 fzero fzero = refl
orth₃₆ₗ1812 fzero (fsuc fzero) = refl
orth₃₆ₗ1812 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1812 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1812 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1812 = line-bound≡ B₃₆ A₃₆ₗ1812 9 refl

--   叶 1813: 路径 (12, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1813 : Fin 3 → Fin 1
s₃₆ₗ1813 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1814: 路径 (12, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1814 : Fin 3 → Fin 1
s₃₆ₗ1814 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1815: 路径 (12, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1815 : Fin 3 → Fin 1
s₃₆ₗ1815 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1816: 路径 (12, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1816 : Fin 3 → Fin 1
s₃₆ₗ1816 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1817: 路径 (12, 7, 6, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1817 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1817 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1817 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1817 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1817 fzero fzero = refl
orth₃₆ₗ1817 fzero (fsuc fzero) = refl
orth₃₆ₗ1817 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1817 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1817 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1817 = line-bound≡ B₃₆ A₃₆ₗ1817 9 refl

--   叶 1818: 路径 (12, 7, 6, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1818 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1818 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1818 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1818 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1818 fzero fzero = refl
orth₃₆ₗ1818 fzero (fsuc fzero) = refl
orth₃₆ₗ1818 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1818 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1818 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1818 = line-bound≡ B₃₆ A₃₆ₗ1818 9 refl

--   叶 1819: 路径 (12, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1819 : Fin 2 → Fin 1
s₃₆ₗ1819 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1820: 路径 (12, 7, 6, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1820 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1820 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1820 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1820 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1820 fzero fzero = refl
orth₃₆ₗ1820 fzero (fsuc fzero) = refl
orth₃₆ₗ1820 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1820 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1820 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1820 = line-bound≡ B₃₆ A₃₆ₗ1820 9 refl

--   叶 1821: 路径 (12, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1821 : Fin 2 → Fin 1
s₃₆ₗ1821 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1822: 路径 (12, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1822 : Fin 2 → Fin 1
s₃₆ₗ1822 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1823: 路径 (12, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1823 : Fin 3 → Fin 1
s₃₆ₗ1823 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1824: 路径 (12, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1824 : Fin 3 → Fin 1
s₃₆ₗ1824 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1825: 路径 (12, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1825 : Fin 3 → Fin 1
s₃₆ₗ1825 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1826: 路径 (12, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1826 : Fin 3 → Fin 1
s₃₆ₗ1826 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1827: 路径 (12, 8, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1827 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1827 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1827 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1827 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1827 fzero fzero = refl
orth₃₆ₗ1827 fzero (fsuc fzero) = refl
orth₃₆ₗ1827 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1827 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1827 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1827 = line-bound≡ B₃₆ A₃₆ₗ1827 9 refl

--   叶 1828: 路径 (12, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1828 : Fin 3 → Fin 1
s₃₆ₗ1828 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1829: 路径 (12, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1829 : Fin 3 → Fin 1
s₃₆ₗ1829 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1830: 路径 (12, 8, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1830 : Fin 3 → Fin 1
s₃₆ₗ1830 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1831: 路径 (12, 8, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1831 : Fin 3 → Fin 1
s₃₆ₗ1831 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1832: 路径 (12, 8, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1832 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1832 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1832 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1832 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1832 fzero fzero = refl
orth₃₆ₗ1832 fzero (fsuc fzero) = refl
orth₃₆ₗ1832 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1832 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1832 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1832 = line-bound≡ B₃₆ A₃₆ₗ1832 9 refl

--   叶 1833: 路径 (12, 8, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1833 : Fin 2 → Fin 1
s₃₆ₗ1833 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1834: 路径 (12, 8, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1834 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1834 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1834 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1834 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1834 fzero fzero = refl
orth₃₆ₗ1834 fzero (fsuc fzero) = refl
orth₃₆ₗ1834 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1834 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1834 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1834 = line-bound≡ B₃₆ A₃₆ₗ1834 9 refl

--   叶 1835: 路径 (12, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1835 : Fin 3 → Fin 1
s₃₆ₗ1835 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1836: 路径 (12, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1836 : Fin 3 → Fin 1
s₃₆ₗ1836 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1837: 路径 (12, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1837 : Fin 3 → Fin 1
s₃₆ₗ1837 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1838: 路径 (12, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1838 : Fin 3 → Fin 1
s₃₆ₗ1838 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1839: 路径 (12, 8, 5, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1839 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1839 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1839 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1839 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1839 fzero fzero = refl
orth₃₆ₗ1839 fzero (fsuc fzero) = refl
orth₃₆ₗ1839 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1839 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1839 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1839 = line-bound≡ B₃₆ A₃₆ₗ1839 9 refl

--   叶 1840: 路径 (12, 8, 5, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1840 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1840 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1840 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1840 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1840 fzero fzero = refl
orth₃₆ₗ1840 fzero (fsuc fzero) = refl
orth₃₆ₗ1840 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1840 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1840 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1840 = line-bound≡ B₃₆ A₃₆ₗ1840 9 refl

--   叶 1841: 路径 (12, 8, 5, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1841 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1841 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1841 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1841 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1841 fzero fzero = refl
orth₃₆ₗ1841 fzero (fsuc fzero) = refl
orth₃₆ₗ1841 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1841 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1841 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1841 = line-bound≡ B₃₆ A₃₆ₗ1841 9 refl

--   叶 1842: 路径 (12, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1842 : Fin 2 → Fin 1
s₃₆ₗ1842 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1843: 路径 (12, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1843 : Fin 3 → Fin 1
s₃₆ₗ1843 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1844: 路径 (12, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1844 : Fin 3 → Fin 1
s₃₆ₗ1844 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1845: 路径 (12, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1845 : Fin 3 → Fin 1
s₃₆ₗ1845 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1846: 路径 (12, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1846 : Fin 3 → Fin 1
s₃₆ₗ1846 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1847: 路径 (12, 8, 6, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1847 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1847 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1847 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1847 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1847 fzero fzero = refl
orth₃₆ₗ1847 fzero (fsuc fzero) = refl
orth₃₆ₗ1847 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1847 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1847 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1847 = line-bound≡ B₃₆ A₃₆ₗ1847 9 refl

--   叶 1848: 路径 (12, 8, 6, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1848 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1848 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1848 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1848 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1848 fzero fzero = refl
orth₃₆ₗ1848 fzero (fsuc fzero) = refl
orth₃₆ₗ1848 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1848 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1848 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1848 = line-bound≡ B₃₆ A₃₆ₗ1848 9 refl

--   叶 1849: 路径 (12, 8, 6, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1849 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1849 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1849 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1849 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1849 fzero fzero = refl
orth₃₆ₗ1849 fzero (fsuc fzero) = refl
orth₃₆ₗ1849 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1849 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1849 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1849 = line-bound≡ B₃₆ A₃₆ₗ1849 9 refl

--   叶 1850: 路径 (12, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1850 : Fin 3 → Fin 1
s₃₆ₗ1850 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1851: 路径 (12, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1851 : Fin 3 → Fin 1
s₃₆ₗ1851 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1852: 路径 (12, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1852 : Fin 3 → Fin 1
s₃₆ₗ1852 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1853: 路径 (12, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1853 : Fin 3 → Fin 1
s₃₆ₗ1853 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1854: 路径 (12, 8, 6, 5, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1854 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1854 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1854 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1854 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1854 fzero fzero = refl
orth₃₆ₗ1854 fzero (fsuc fzero) = refl
orth₃₆ₗ1854 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1854 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1854 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1854 = line-bound≡ B₃₆ A₃₆ₗ1854 9 refl

--   叶 1855: 路径 (12, 8, 6, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1855 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1855 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1855 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1855 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1855 fzero fzero = refl
orth₃₆ₗ1855 fzero (fsuc fzero) = refl
orth₃₆ₗ1855 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1855 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1855 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1855 = line-bound≡ B₃₆ A₃₆ₗ1855 9 refl

--   叶 1856: 路径 (12, 8, 6, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1856 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1856 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1856 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1856 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1856 fzero fzero = refl
orth₃₆ₗ1856 fzero (fsuc fzero) = refl
orth₃₆ₗ1856 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1856 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1856 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1856 = line-bound≡ B₃₆ A₃₆ₗ1856 9 refl

--   叶 1857: 路径 (12, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1857 : Fin 2 → Fin 1
s₃₆ₗ1857 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1858: 路径 (12, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1858 : Fin 2 → Fin 1
s₃₆ₗ1858 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1859: 路径 (12, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1859 : Fin 3 → Fin 1
s₃₆ₗ1859 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1860: 路径 (12, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1860 : Fin 3 → Fin 1
s₃₆ₗ1860 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1861: 路径 (12, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1861 : Fin 3 → Fin 1
s₃₆ₗ1861 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1862: 路径 (12, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1862 : Fin 3 → Fin 1
s₃₆ₗ1862 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1863: 路径 (12, 8, 7, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1863 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1863 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1863 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1863 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1863 fzero fzero = refl
orth₃₆ₗ1863 fzero (fsuc fzero) = refl
orth₃₆ₗ1863 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1863 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1863 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1863 = line-bound≡ B₃₆ A₃₆ₗ1863 9 refl

--   叶 1864: 路径 (12, 8, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1864 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1864 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1864 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1864 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1864 fzero fzero = refl
orth₃₆ₗ1864 fzero (fsuc fzero) = refl
orth₃₆ₗ1864 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1864 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1864 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1864 = line-bound≡ B₃₆ A₃₆ₗ1864 9 refl

--   叶 1865: 路径 (12, 8, 7, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1865 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1865 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1865 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1865 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1865 fzero fzero = refl
orth₃₆ₗ1865 fzero (fsuc fzero) = refl
orth₃₆ₗ1865 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1865 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1865 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1865 = line-bound≡ B₃₆ A₃₆ₗ1865 9 refl

--   叶 1866: 路径 (12, 8, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1866 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1866 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1866 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1866 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1866 fzero fzero = refl
orth₃₆ₗ1866 fzero (fsuc fzero) = refl
orth₃₆ₗ1866 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1866 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1866 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1866 = line-bound≡ B₃₆ A₃₆ₗ1866 9 refl

--   叶 1867: 路径 (12, 8, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1867 : Fin 3 → Fin 1
s₃₆ₗ1867 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1868: 路径 (12, 8, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1868 : Fin 3 → Fin 1
s₃₆ₗ1868 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1869: 路径 (12, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1869 : Fin 3 → Fin 1
s₃₆ₗ1869 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1870: 路径 (12, 8, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1870 : Fin 3 → Fin 1
s₃₆ₗ1870 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1871: 路径 (12, 8, 7, 6, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1871 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1871 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1871 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1871 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1871 fzero fzero = refl
orth₃₆ₗ1871 fzero (fsuc fzero) = refl
orth₃₆ₗ1871 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1871 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1871 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1871 = line-bound≡ B₃₆ A₃₆ₗ1871 9 refl

--   叶 1872: 路径 (12, 8, 7, 6, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1872 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1872 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1872 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1872 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1872 fzero fzero = refl
orth₃₆ₗ1872 fzero (fsuc fzero) = refl
orth₃₆ₗ1872 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1872 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1872 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1872 = line-bound≡ B₃₆ A₃₆ₗ1872 9 refl

--   叶 1873: 路径 (12, 8, 7, 6, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1873 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1873 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1873 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1873 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1873 fzero fzero = refl
orth₃₆ₗ1873 fzero (fsuc fzero) = refl
orth₃₆ₗ1873 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1873 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1873 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1873 = line-bound≡ B₃₆ A₃₆ₗ1873 9 refl

--   叶 1874: 路径 (12, 8, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1874 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1874 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1874 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1874 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1874 fzero fzero = refl
orth₃₆ₗ1874 fzero (fsuc fzero) = refl
orth₃₆ₗ1874 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1874 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1874 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1874 = line-bound≡ B₃₆ A₃₆ₗ1874 9 refl

--   叶 1875: 路径 (12, 8, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1875 : Fin 2 → Fin 1
s₃₆ₗ1875 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1876: 路径 (12, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1876 : Fin 2 → Fin 1
s₃₆ₗ1876 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1877: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1877 : Fin 2 → Fin 1
s₃₆ₗ1877 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1878: 路径 (12, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1878 : Fin 3 → Fin 1
s₃₆ₗ1878 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1879: 路径 (12, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1879 : Fin 3 → Fin 1
s₃₆ₗ1879 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1880: 路径 (12, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1880 : Fin 3 → Fin 1
s₃₆ₗ1880 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1881: 路径 (12, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1881 : Fin 3 → Fin 1
s₃₆ₗ1881 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1882: 路径 (12, 9, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1882 : Fin 3 → Fin 1
s₃₆ₗ1882 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1883: 路径 (12, 9, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1883 : Fin 3 → Fin 1
s₃₆ₗ1883 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1884: 路径 (12, 9, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1884 : Fin 3 → Fin 1
s₃₆ₗ1884 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1885: 路径 (12, 9, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1885 : Fin 3 → Fin 1
s₃₆ₗ1885 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1886: 路径 (12, 9, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1886 : Fin 2 → Fin 1
s₃₆ₗ1886 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1887: 路径 (12, 9, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1887 : Fin 3 → Fin 1
s₃₆ₗ1887 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1888: 路径 (12, 9, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1888 : Fin 3 → Fin 1
s₃₆ₗ1888 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1889: 路径 (12, 9, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1889 : Fin 3 → Fin 1
s₃₆ₗ1889 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1890: 路径 (12, 9, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1890 : Fin 3 → Fin 1
s₃₆ₗ1890 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1891: 路径 (12, 9, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1891 : Fin 3 → Fin 1
s₃₆ₗ1891 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1892: 路径 (12, 9, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1892 : Fin 3 → Fin 1
s₃₆ₗ1892 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1893: 路径 (12, 9, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1893 : Fin 3 → Fin 1
s₃₆ₗ1893 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1894: 路径 (12, 9, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1894 : Fin 3 → Fin 1
s₃₆ₗ1894 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1895: 路径 (12, 9, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1895 : Fin 2 → Fin 1
s₃₆ₗ1895 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1896: 路径 (12, 9, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1896 : Fin 2 → Fin 1
s₃₆ₗ1896 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1897: 路径 (12, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1897 : Fin 3 → Fin 1
s₃₆ₗ1897 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1898: 路径 (12, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1898 : Fin 3 → Fin 1
s₃₆ₗ1898 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1899: 路径 (12, 9, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1899 : Fin 3 → Fin 1
s₃₆ₗ1899 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1900: 路径 (12, 9, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1900 : Fin 3 → Fin 1
s₃₆ₗ1900 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1901: 路径 (12, 9, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1901 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1901 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1901 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1901 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1901 fzero fzero = refl
orth₃₆ₗ1901 fzero (fsuc fzero) = refl
orth₃₆ₗ1901 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1901 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1901 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1901 = line-bound≡ B₃₆ A₃₆ₗ1901 9 refl

--   叶 1902: 路径 (12, 9, 4, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1902 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1902 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1902 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1902 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1902 fzero fzero = refl
orth₃₆ₗ1902 fzero (fsuc fzero) = refl
orth₃₆ₗ1902 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1902 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1902 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1902 = line-bound≡ B₃₆ A₃₆ₗ1902 9 refl

--   叶 1903: 路径 (12, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1903 : Fin 2 → Fin 1
s₃₆ₗ1903 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1904: 路径 (12, 9, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1904 : Fin 3 → Fin 1
s₃₆ₗ1904 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1905: 路径 (12, 9, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1905 : Fin 3 → Fin 1
s₃₆ₗ1905 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1906: 路径 (12, 9, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1906 : Fin 3 → Fin 1
s₃₆ₗ1906 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1907: 路径 (12, 9, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1907 : Fin 3 → Fin 1
s₃₆ₗ1907 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1908: 路径 (12, 9, 5, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1908 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1908 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1908 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1908 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1908 fzero fzero = refl
orth₃₆ₗ1908 fzero (fsuc fzero) = refl
orth₃₆ₗ1908 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1908 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1908 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1908 = line-bound≡ B₃₆ A₃₆ₗ1908 9 refl

--   叶 1909: 路径 (12, 9, 5, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1909 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1909 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1909 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1909 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1909 fzero fzero = refl
orth₃₆ₗ1909 fzero (fsuc fzero) = refl
orth₃₆ₗ1909 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1909 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1909 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1909 = line-bound≡ B₃₆ A₃₆ₗ1909 9 refl

--   叶 1910: 路径 (12, 9, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1910 : Fin 3 → Fin 1
s₃₆ₗ1910 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1911: 路径 (12, 9, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1911 : Fin 3 → Fin 1
s₃₆ₗ1911 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1912: 路径 (12, 9, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1912 : Fin 3 → Fin 1
s₃₆ₗ1912 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1913: 路径 (12, 9, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1913 : Fin 3 → Fin 1
s₃₆ₗ1913 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1914: 路径 (12, 9, 5, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1914 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1914 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1914 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1914 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1914 fzero fzero = refl
orth₃₆ₗ1914 fzero (fsuc fzero) = refl
orth₃₆ₗ1914 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1914 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1914 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1914 = line-bound≡ B₃₆ A₃₆ₗ1914 9 refl

--   叶 1915: 路径 (12, 9, 5, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1915 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1915 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1915 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1915 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1915 fzero fzero = refl
orth₃₆ₗ1915 fzero (fsuc fzero) = refl
orth₃₆ₗ1915 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1915 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1915 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1915 = line-bound≡ B₃₆ A₃₆ₗ1915 9 refl

--   叶 1916: 路径 (12, 9, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1916 : Fin 2 → Fin 1
s₃₆ₗ1916 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1917: 路径 (12, 9, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1917 : Fin 2 → Fin 1
s₃₆ₗ1917 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1918: 路径 (12, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1918 : Fin 3 → Fin 1
s₃₆ₗ1918 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1919: 路径 (12, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1919 : Fin 3 → Fin 1
s₃₆ₗ1919 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1920: 路径 (12, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1920 : Fin 3 → Fin 1
s₃₆ₗ1920 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1921: 路径 (12, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1921 : Fin 3 → Fin 1
s₃₆ₗ1921 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1922: 路径 (12, 9, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1922 : Fin 3 → Fin 1
s₃₆ₗ1922 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1923: 路径 (12, 9, 6, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1923 : Fin 3 → Fin 1
s₃₆ₗ1923 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1924: 路径 (12, 9, 6, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1924 : Fin 3 → Fin 1
s₃₆ₗ1924 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1925: 路径 (12, 9, 6, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1925 : Fin 3 → Fin 1
s₃₆ₗ1925 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1926: 路径 (12, 9, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1926 : Fin 2 → Fin 1
s₃₆ₗ1926 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1927: 路径 (12, 9, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1927 : Fin 3 → Fin 1
s₃₆ₗ1927 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1928: 路径 (12, 9, 6, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1928 : Fin 3 → Fin 1
s₃₆ₗ1928 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1929: 路径 (12, 9, 6, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1929 : Fin 3 → Fin 1
s₃₆ₗ1929 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1930: 路径 (12, 9, 6, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1930 : Fin 3 → Fin 1
s₃₆ₗ1930 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1931: 路径 (12, 9, 6, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1931 : Fin 3 → Fin 1
s₃₆ₗ1931 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1932: 路径 (12, 9, 6, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1932 : Fin 3 → Fin 1
s₃₆ₗ1932 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1933: 路径 (12, 9, 6, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1933 : Fin 3 → Fin 1
s₃₆ₗ1933 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1934: 路径 (12, 9, 6, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1934 : Fin 3 → Fin 1
s₃₆ₗ1934 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1935: 路径 (12, 9, 6, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1935 : Fin 2 → Fin 1
s₃₆ₗ1935 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1936: 路径 (12, 9, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1936 : Fin 2 → Fin 1
s₃₆ₗ1936 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1937: 路径 (12, 9, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1937 : Fin 3 → Fin 1
s₃₆ₗ1937 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1938: 路径 (12, 9, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1938 : Fin 3 → Fin 1
s₃₆ₗ1938 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1939: 路径 (12, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1939 : Fin 3 → Fin 1
s₃₆ₗ1939 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1940: 路径 (12, 9, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1940 : Fin 3 → Fin 1
s₃₆ₗ1940 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1941: 路径 (12, 9, 6, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1941 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1941 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1941 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1941 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1941 fzero fzero = refl
orth₃₆ₗ1941 fzero (fsuc fzero) = refl
orth₃₆ₗ1941 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1941 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1941 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1941 = line-bound≡ B₃₆ A₃₆ₗ1941 9 refl

--   叶 1942: 路径 (12, 9, 6, 4, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1942 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1942 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1942 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1942 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1942 fzero fzero = refl
orth₃₆ₗ1942 fzero (fsuc fzero) = refl
orth₃₆ₗ1942 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1942 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1942 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1942 = line-bound≡ B₃₆ A₃₆ₗ1942 9 refl

--   叶 1943: 路径 (12, 9, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1943 : Fin 2 → Fin 1
s₃₆ₗ1943 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1944: 路径 (12, 9, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1944 : Fin 3 → Fin 1
s₃₆ₗ1944 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1945: 路径 (12, 9, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1945 : Fin 3 → Fin 1
s₃₆ₗ1945 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1946: 路径 (12, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1946 : Fin 3 → Fin 1
s₃₆ₗ1946 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1947: 路径 (12, 9, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1947 : Fin 3 → Fin 1
s₃₆ₗ1947 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1948: 路径 (12, 9, 6, 5, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1948 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1948 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1948 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1948 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1948 fzero fzero = refl
orth₃₆ₗ1948 fzero (fsuc fzero) = refl
orth₃₆ₗ1948 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1948 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1948 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1948 = line-bound≡ B₃₆ A₃₆ₗ1948 9 refl

--   叶 1949: 路径 (12, 9, 6, 5, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1949 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1949 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1949 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1949 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1949 fzero fzero = refl
orth₃₆ₗ1949 fzero (fsuc fzero) = refl
orth₃₆ₗ1949 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1949 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1949 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1949 = line-bound≡ B₃₆ A₃₆ₗ1949 9 refl

--   叶 1950: 路径 (12, 9, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1950 : Fin 3 → Fin 1
s₃₆ₗ1950 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1951: 路径 (12, 9, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1951 : Fin 3 → Fin 1
s₃₆ₗ1951 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1952: 路径 (12, 9, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1952 : Fin 3 → Fin 1
s₃₆ₗ1952 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1953: 路径 (12, 9, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1953 : Fin 3 → Fin 1
s₃₆ₗ1953 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1954: 路径 (12, 9, 6, 5, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1954 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1954 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1954 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1954 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1954 fzero fzero = refl
orth₃₆ₗ1954 fzero (fsuc fzero) = refl
orth₃₆ₗ1954 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1954 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1954 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1954 = line-bound≡ B₃₆ A₃₆ₗ1954 9 refl

--   叶 1955: 路径 (12, 9, 6, 5, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1955 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1955 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1955 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1955 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1955 fzero fzero = refl
orth₃₆ₗ1955 fzero (fsuc fzero) = refl
orth₃₆ₗ1955 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1955 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1955 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1955 = line-bound≡ B₃₆ A₃₆ₗ1955 9 refl

--   叶 1956: 路径 (12, 9, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1956 : Fin 2 → Fin 1
s₃₆ₗ1956 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1957: 路径 (12, 9, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1957 : Fin 2 → Fin 1
s₃₆ₗ1957 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1958: 路径 (12, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1958 : Fin 2 → Fin 1
s₃₆ₗ1958 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1959: 路径 (12, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1959 : Fin 3 → Fin 1
s₃₆ₗ1959 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1960: 路径 (12, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1960 : Fin 3 → Fin 1
s₃₆ₗ1960 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1961: 路径 (12, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1961 : Fin 3 → Fin 1
s₃₆ₗ1961 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1962: 路径 (12, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1962 : Fin 3 → Fin 1
s₃₆ₗ1962 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1963: 路径 (12, 9, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1963 : Fin 3 → Fin 1
s₃₆ₗ1963 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1964: 路径 (12, 9, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1964 : Fin 3 → Fin 1
s₃₆ₗ1964 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1965: 路径 (12, 9, 7, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1965 : Fin 3 → Fin 1
s₃₆ₗ1965 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1966: 路径 (12, 9, 7, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1966 : Fin 3 → Fin 1
s₃₆ₗ1966 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1967: 路径 (12, 9, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1967 : Fin 2 → Fin 1
s₃₆ₗ1967 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1968: 路径 (12, 9, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1968 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1968 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1968 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1968 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1968 fzero fzero = refl
orth₃₆ₗ1968 fzero (fsuc fzero) = refl
orth₃₆ₗ1968 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1968 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1968 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1968 = line-bound≡ B₃₆ A₃₆ₗ1968 9 refl

--   叶 1969: 路径 (12, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1969 : Fin 3 → Fin 1
s₃₆ₗ1969 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1970: 路径 (12, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1970 : Fin 3 → Fin 1
s₃₆ₗ1970 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1971: 路径 (12, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1971 : Fin 3 → Fin 1
s₃₆ₗ1971 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1972: 路径 (12, 9, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1972 : Fin 3 → Fin 1
s₃₆ₗ1972 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1973: 路径 (12, 9, 7, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1973 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1973 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1973 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1973 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1973 fzero fzero = refl
orth₃₆ₗ1973 fzero (fsuc fzero) = refl
orth₃₆ₗ1973 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1973 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1973 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1973 = line-bound≡ B₃₆ A₃₆ₗ1973 9 refl

--   叶 1974: 路径 (12, 9, 7, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1974 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1974 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1974 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1974 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1974 fzero fzero = refl
orth₃₆ₗ1974 fzero (fsuc fzero) = refl
orth₃₆ₗ1974 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1974 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1974 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1974 = line-bound≡ B₃₆ A₃₆ₗ1974 9 refl

--   叶 1975: 路径 (12, 9, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1975 : Fin 2 → Fin 1
s₃₆ₗ1975 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1976: 路径 (12, 9, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1976 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1976 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1976 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1976 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1976 fzero fzero = refl
orth₃₆ₗ1976 fzero (fsuc fzero) = refl
orth₃₆ₗ1976 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1976 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1976 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1976 = line-bound≡ B₃₆ A₃₆ₗ1976 9 refl

--   叶 1977: 路径 (12, 9, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1977 : Fin 3 → Fin 1
s₃₆ₗ1977 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1978: 路径 (12, 9, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1978 : Fin 3 → Fin 1
s₃₆ₗ1978 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1979: 路径 (12, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1979 : Fin 3 → Fin 1
s₃₆ₗ1979 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1980: 路径 (12, 9, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1980 : Fin 3 → Fin 1
s₃₆ₗ1980 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1981: 路径 (12, 9, 7, 6, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1981 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1981 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1981 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1981 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1981 fzero fzero = refl
orth₃₆ₗ1981 fzero (fsuc fzero) = refl
orth₃₆ₗ1981 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1981 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1981 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1981 = line-bound≡ B₃₆ A₃₆ₗ1981 9 refl

--   叶 1982: 路径 (12, 9, 7, 6, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1982 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1982 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1982 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1982 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1982 fzero fzero = refl
orth₃₆ₗ1982 fzero (fsuc fzero) = refl
orth₃₆ₗ1982 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1982 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1982 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1982 = line-bound≡ B₃₆ A₃₆ₗ1982 9 refl

--   叶 1983: 路径 (12, 9, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1983 : Fin 3 → Fin 1
s₃₆ₗ1983 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1984: 路径 (12, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1984 : Fin 3 → Fin 1
s₃₆ₗ1984 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1985: 路径 (12, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1985 : Fin 3 → Fin 1
s₃₆ₗ1985 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1986: 路径 (12, 9, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1986 : Fin 3 → Fin 1
s₃₆ₗ1986 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1987: 路径 (12, 9, 7, 6, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1987 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1987 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1987 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1987 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1987 fzero fzero = refl
orth₃₆ₗ1987 fzero (fsuc fzero) = refl
orth₃₆ₗ1987 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1987 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1987 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1987 = line-bound≡ B₃₆ A₃₆ₗ1987 9 refl

--   叶 1988: 路径 (12, 9, 7, 6, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1988 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1988 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1988 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1988 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1988 fzero fzero = refl
orth₃₆ₗ1988 fzero (fsuc fzero) = refl
orth₃₆ₗ1988 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1988 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1988 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1988 = line-bound≡ B₃₆ A₃₆ₗ1988 9 refl

--   叶 1989: 路径 (12, 9, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1989 : Fin 2 → Fin 1
s₃₆ₗ1989 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1990: 路径 (12, 9, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1990 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1990 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1990 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1990 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1990 fzero fzero = refl
orth₃₆ₗ1990 fzero (fsuc fzero) = refl
orth₃₆ₗ1990 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1990 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1990 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1990 = line-bound≡ B₃₆ A₃₆ₗ1990 9 refl

--   叶 1991: 路径 (12, 9, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1991 : Fin 2 → Fin 1
s₃₆ₗ1991 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1992: 路径 (12, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1992 : Fin 2 → Fin 1
s₃₆ₗ1992 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1993: 路径 (12, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1993 : Fin 3 → Fin 1
s₃₆ₗ1993 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1994: 路径 (12, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1994 : Fin 3 → Fin 1
s₃₆ₗ1994 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1995: 路径 (12, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1995 : Fin 3 → Fin 1
s₃₆ₗ1995 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1996: 路径 (12, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1996 : Fin 3 → Fin 1
s₃₆ₗ1996 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1997: 路径 (12, 9, 8, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1997 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1997 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1997 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1997 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1997 fzero fzero = refl
orth₃₆ₗ1997 fzero (fsuc fzero) = refl
orth₃₆ₗ1997 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1997 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1997 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1997 = line-bound≡ B₃₆ A₃₆ₗ1997 9 refl

--   叶 1998: 路径 (12, 9, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1998 : Fin 3 → Fin 1
s₃₆ₗ1998 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1999: 路径 (12, 9, 8, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1999 : Fin 3 → Fin 1
s₃₆ₗ1999 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2000: 路径 (12, 9, 8, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2000 : Fin 3 → Fin 1
s₃₆ₗ2000 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2001: 路径 (12, 9, 8, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2001 : Fin 3 → Fin 1
s₃₆ₗ2001 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2002: 路径 (12, 9, 8, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2002 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2002 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2002 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2002 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2002 fzero fzero = refl
orth₃₆ₗ2002 fzero (fsuc fzero) = refl
orth₃₆ₗ2002 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2002 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2002 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2002 = line-bound≡ B₃₆ A₃₆ₗ2002 9 refl

--   叶 2003: 路径 (12, 9, 8, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2003 : Fin 2 → Fin 1
s₃₆ₗ2003 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2004: 路径 (12, 9, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2004 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2004 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2004 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2004 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2004 fzero fzero = refl
orth₃₆ₗ2004 fzero (fsuc fzero) = refl
orth₃₆ₗ2004 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2004 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2004 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2004 = line-bound≡ B₃₆ A₃₆ₗ2004 9 refl

--   叶 2005: 路径 (12, 9, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2005 : Fin 3 → Fin 1
s₃₆ₗ2005 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2006: 路径 (12, 9, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2006 : Fin 3 → Fin 1
s₃₆ₗ2006 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2007: 路径 (12, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2007 : Fin 3 → Fin 1
s₃₆ₗ2007 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2008: 路径 (12, 9, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2008 : Fin 3 → Fin 1
s₃₆ₗ2008 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2009: 路径 (12, 9, 8, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2009 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2009 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2009 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2009 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2009 fzero fzero = refl
orth₃₆ₗ2009 fzero (fsuc fzero) = refl
orth₃₆ₗ2009 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2009 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2009 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2009 = line-bound≡ B₃₆ A₃₆ₗ2009 9 refl

--   叶 2010: 路径 (12, 9, 8, 5, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2010 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2010 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2010 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2010 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2010 fzero fzero = refl
orth₃₆ₗ2010 fzero (fsuc fzero) = refl
orth₃₆ₗ2010 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2010 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2010 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2010 = line-bound≡ B₃₆ A₃₆ₗ2010 9 refl

--   叶 2011: 路径 (12, 9, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2011 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2011 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2011 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2011 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2011 fzero fzero = refl
orth₃₆ₗ2011 fzero (fsuc fzero) = refl
orth₃₆ₗ2011 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2011 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2011 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2011 = line-bound≡ B₃₆ A₃₆ₗ2011 9 refl

--   叶 2012: 路径 (12, 9, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2012 : Fin 2 → Fin 1
s₃₆ₗ2012 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2013: 路径 (12, 9, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2013 : Fin 3 → Fin 1
s₃₆ₗ2013 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2014: 路径 (12, 9, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2014 : Fin 3 → Fin 1
s₃₆ₗ2014 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2015: 路径 (12, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2015 : Fin 3 → Fin 1
s₃₆ₗ2015 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2016: 路径 (12, 9, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2016 : Fin 3 → Fin 1
s₃₆ₗ2016 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2017: 路径 (12, 9, 8, 6, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2017 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2017 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2017 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2017 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2017 fzero fzero = refl
orth₃₆ₗ2017 fzero (fsuc fzero) = refl
orth₃₆ₗ2017 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2017 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2017 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2017 = line-bound≡ B₃₆ A₃₆ₗ2017 9 refl

--   叶 2018: 路径 (12, 9, 8, 6, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2018 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2018 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2018 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2018 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2018 fzero fzero = refl
orth₃₆ₗ2018 fzero (fsuc fzero) = refl
orth₃₆ₗ2018 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2018 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2018 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2018 = line-bound≡ B₃₆ A₃₆ₗ2018 9 refl

--   叶 2019: 路径 (12, 9, 8, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2019 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2019 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2019 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2019 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2019 fzero fzero = refl
orth₃₆ₗ2019 fzero (fsuc fzero) = refl
orth₃₆ₗ2019 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2019 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2019 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2019 = line-bound≡ B₃₆ A₃₆ₗ2019 9 refl

--   叶 2020: 路径 (12, 9, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2020 : Fin 3 → Fin 1
s₃₆ₗ2020 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2021: 路径 (12, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2021 : Fin 3 → Fin 1
s₃₆ₗ2021 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2022: 路径 (12, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2022 : Fin 3 → Fin 1
s₃₆ₗ2022 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2023: 路径 (12, 9, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2023 : Fin 3 → Fin 1
s₃₆ₗ2023 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2024: 路径 (12, 9, 8, 6, 5, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2024 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2024 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2024 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2024 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2024 fzero fzero = refl
orth₃₆ₗ2024 fzero (fsuc fzero) = refl
orth₃₆ₗ2024 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2024 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2024 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2024 = line-bound≡ B₃₆ A₃₆ₗ2024 9 refl

--   叶 2025: 路径 (12, 9, 8, 6, 5, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2025 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2025 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2025 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2025 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2025 fzero fzero = refl
orth₃₆ₗ2025 fzero (fsuc fzero) = refl
orth₃₆ₗ2025 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2025 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2025 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2025 = line-bound≡ B₃₆ A₃₆ₗ2025 9 refl

--   叶 2026: 路径 (12, 9, 8, 6, 5, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2026 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2026 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2026 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2026 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2026 fzero fzero = refl
orth₃₆ₗ2026 fzero (fsuc fzero) = refl
orth₃₆ₗ2026 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2026 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2026 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2026 = line-bound≡ B₃₆ A₃₆ₗ2026 9 refl

--   叶 2027: 路径 (12, 9, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2027 : Fin 2 → Fin 1
s₃₆ₗ2027 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2028: 路径 (12, 9, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2028 : Fin 2 → Fin 1
s₃₆ₗ2028 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2029: 路径 (12, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2029 : Fin 3 → Fin 1
s₃₆ₗ2029 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2030: 路径 (12, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2030 : Fin 3 → Fin 1
s₃₆ₗ2030 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2031: 路径 (12, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2031 : Fin 3 → Fin 1
s₃₆ₗ2031 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2032: 路径 (12, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2032 : Fin 3 → Fin 1
s₃₆ₗ2032 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2033: 路径 (12, 9, 8, 7, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2033 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2033 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2033 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2033 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2033 fzero fzero = refl
orth₃₆ₗ2033 fzero (fsuc fzero) = refl
orth₃₆ₗ2033 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2033 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2033 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2033 = line-bound≡ B₃₆ A₃₆ₗ2033 9 refl

--   叶 2034: 路径 (12, 9, 8, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2034 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2034 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2034 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2034 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2034 fzero fzero = refl
orth₃₆ₗ2034 fzero (fsuc fzero) = refl
orth₃₆ₗ2034 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2034 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2034 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2034 = line-bound≡ B₃₆ A₃₆ₗ2034 9 refl

--   叶 2035: 路径 (12, 9, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2035 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2035 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2035 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2035 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2035 fzero fzero = refl
orth₃₆ₗ2035 fzero (fsuc fzero) = refl
orth₃₆ₗ2035 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2035 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2035 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2035 = line-bound≡ B₃₆ A₃₆ₗ2035 9 refl

--   叶 2036: 路径 (12, 9, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2036 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2036 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2036 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2036 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2036 fzero fzero = refl
orth₃₆ₗ2036 fzero (fsuc fzero) = refl
orth₃₆ₗ2036 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2036 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2036 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2036 = line-bound≡ B₃₆ A₃₆ₗ2036 9 refl

--   叶 2037: 路径 (12, 9, 8, 7, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2037 : Fin 3 → Fin 1
s₃₆ₗ2037 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2038: 路径 (12, 9, 8, 7, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2038 : Fin 3 → Fin 1
s₃₆ₗ2038 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2039: 路径 (12, 9, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2039 : Fin 3 → Fin 1
s₃₆ₗ2039 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2040: 路径 (12, 9, 8, 7, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2040 : Fin 3 → Fin 1
s₃₆ₗ2040 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2041: 路径 (12, 9, 8, 7, 6, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2041 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2041 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2041 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2041 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2041 fzero fzero = refl
orth₃₆ₗ2041 fzero (fsuc fzero) = refl
orth₃₆ₗ2041 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2041 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2041 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2041 = line-bound≡ B₃₆ A₃₆ₗ2041 9 refl

--   叶 2042: 路径 (12, 9, 8, 7, 6, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2042 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2042 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2042 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2042 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2042 fzero fzero = refl
orth₃₆ₗ2042 fzero (fsuc fzero) = refl
orth₃₆ₗ2042 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2042 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2042 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2042 = line-bound≡ B₃₆ A₃₆ₗ2042 9 refl

--   叶 2043: 路径 (12, 9, 8, 7, 6, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2043 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2043 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2043 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2043 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2043 fzero fzero = refl
orth₃₆ₗ2043 fzero (fsuc fzero) = refl
orth₃₆ₗ2043 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2043 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2043 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2043 = line-bound≡ B₃₆ A₃₆ₗ2043 9 refl

--   叶 2044: 路径 (12, 9, 8, 7, 6, 5), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2044 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2044 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2044 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2044 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2044 fzero fzero = refl
orth₃₆ₗ2044 fzero (fsuc fzero) = refl
orth₃₆ₗ2044 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2044 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2044 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2044 = line-bound≡ B₃₆ A₃₆ₗ2044 9 refl

--   叶 2045: 路径 (12, 9, 8, 7, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2045 : Fin 2 → Fin 1
s₃₆ₗ2045 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2046: 路径 (12, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2046 : Fin 2 → Fin 1
s₃₆ₗ2046 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2047: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2047 : Fin 2 → Fin 1
s₃₆ₗ2047 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2048: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2048 : Fin 2 → Fin 1
s₃₆ₗ2048 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2049: 路径 (12, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2049 : Fin 3 → Fin 1
s₃₆ₗ2049 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2050: 路径 (12, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2050 : Fin 3 → Fin 1
s₃₆ₗ2050 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2051: 路径 (12, 10, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2051 : Fin 3 → Fin 1
s₃₆ₗ2051 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2052: 路径 (12, 10, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2052 : Fin 3 → Fin 1
s₃₆ₗ2052 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2053: 路径 (12, 10, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2053 : Fin 3 → Fin 1
s₃₆ₗ2053 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2054: 路径 (12, 10, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2054 : Fin 3 → Fin 1
s₃₆ₗ2054 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2055: 路径 (12, 10, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2055 : Fin 3 → Fin 1
s₃₆ₗ2055 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2056: 路径 (12, 10, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2056 : Fin 3 → Fin 1
s₃₆ₗ2056 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2057: 路径 (12, 10, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2057 : Fin 2 → Fin 1
s₃₆ₗ2057 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2058: 路径 (12, 10, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2058 : Fin 3 → Fin 1
s₃₆ₗ2058 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2059: 路径 (12, 10, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2059 : Fin 3 → Fin 1
s₃₆ₗ2059 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2060: 路径 (12, 10, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2060 : Fin 3 → Fin 1
s₃₆ₗ2060 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2061: 路径 (12, 10, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2061 : Fin 3 → Fin 1
s₃₆ₗ2061 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2062: 路径 (12, 10, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2062 : Fin 3 → Fin 1
s₃₆ₗ2062 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2063: 路径 (12, 10, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2063 : Fin 3 → Fin 1
s₃₆ₗ2063 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2064: 路径 (12, 10, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2064 : Fin 3 → Fin 1
s₃₆ₗ2064 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2065: 路径 (12, 10, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2065 : Fin 3 → Fin 1
s₃₆ₗ2065 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2066: 路径 (12, 10, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2066 : Fin 2 → Fin 1
s₃₆ₗ2066 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2067: 路径 (12, 10, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2067 : Fin 2 → Fin 1
s₃₆ₗ2067 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2068: 路径 (12, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2068 : Fin 3 → Fin 1
s₃₆ₗ2068 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2069: 路径 (12, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2069 : Fin 3 → Fin 1
s₃₆ₗ2069 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2070: 路径 (12, 10, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2070 : Fin 3 → Fin 1
s₃₆ₗ2070 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2071: 路径 (12, 10, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2071 : Fin 3 → Fin 1
s₃₆ₗ2071 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2072: 路径 (12, 10, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2072 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2072 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2072 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2072 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2072 fzero fzero = refl
orth₃₆ₗ2072 fzero (fsuc fzero) = refl
orth₃₆ₗ2072 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2072 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2072 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2072 = line-bound≡ B₃₆ A₃₆ₗ2072 9 refl

--   叶 2073: 路径 (12, 10, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2073 : Fin 3 → Fin 1
s₃₆ₗ2073 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2074: 路径 (12, 10, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2074 : Fin 3 → Fin 1
s₃₆ₗ2074 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2075: 路径 (12, 10, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2075 : Fin 3 → Fin 1
s₃₆ₗ2075 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2076: 路径 (12, 10, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2076 : Fin 3 → Fin 1
s₃₆ₗ2076 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2077: 路径 (12, 10, 4, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2077 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2077 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2077 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2077 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2077 fzero fzero = refl
orth₃₆ₗ2077 fzero (fsuc fzero) = refl
orth₃₆ₗ2077 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2077 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2077 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2077 = line-bound≡ B₃₆ A₃₆ₗ2077 9 refl

--   叶 2078: 路径 (12, 10, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2078 : Fin 2 → Fin 1
s₃₆ₗ2078 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2079: 路径 (12, 10, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2079 : Fin 2 → Fin 1
s₃₆ₗ2079 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2080: 路径 (12, 10, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2080 : Fin 3 → Fin 1
s₃₆ₗ2080 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2081: 路径 (12, 10, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2081 : Fin 3 → Fin 1
s₃₆ₗ2081 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2082: 路径 (12, 10, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2082 : Fin 3 → Fin 1
s₃₆ₗ2082 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2083: 路径 (12, 10, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2083 : Fin 3 → Fin 1
s₃₆ₗ2083 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2084: 路径 (12, 10, 5, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2084 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2084 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2084 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2084 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2084 fzero fzero = refl
orth₃₆ₗ2084 fzero (fsuc fzero) = refl
orth₃₆ₗ2084 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2084 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2084 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2084 = line-bound≡ B₃₆ A₃₆ₗ2084 9 refl

--   叶 2085: 路径 (12, 10, 5, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2085 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2085 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2085 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2085 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2085 fzero fzero = refl
orth₃₆ₗ2085 fzero (fsuc fzero) = refl
orth₃₆ₗ2085 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2085 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2085 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2085 = line-bound≡ B₃₆ A₃₆ₗ2085 9 refl

--   叶 2086: 路径 (12, 10, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2086 : Fin 3 → Fin 1
s₃₆ₗ2086 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2087: 路径 (12, 10, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2087 : Fin 3 → Fin 1
s₃₆ₗ2087 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2088: 路径 (12, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2088 : Fin 3 → Fin 1
s₃₆ₗ2088 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2089: 路径 (12, 10, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2089 : Fin 3 → Fin 1
s₃₆ₗ2089 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2090: 路径 (12, 10, 5, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2090 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2090 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2090 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2090 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2090 fzero fzero = refl
orth₃₆ₗ2090 fzero (fsuc fzero) = refl
orth₃₆ₗ2090 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2090 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2090 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2090 = line-bound≡ B₃₆ A₃₆ₗ2090 9 refl

--   叶 2091: 路径 (12, 10, 5, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2091 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2091 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2091 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2091 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2091 fzero fzero = refl
orth₃₆ₗ2091 fzero (fsuc fzero) = refl
orth₃₆ₗ2091 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2091 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2091 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2091 = line-bound≡ B₃₆ A₃₆ₗ2091 9 refl

--   叶 2092: 路径 (12, 10, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2092 : Fin 2 → Fin 1
s₃₆ₗ2092 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2093: 路径 (12, 10, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2093 : Fin 2 → Fin 1
s₃₆ₗ2093 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2094: 路径 (12, 10, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2094 : Fin 3 → Fin 1
s₃₆ₗ2094 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2095: 路径 (12, 10, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2095 : Fin 3 → Fin 1
s₃₆ₗ2095 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2096: 路径 (12, 10, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2096 : Fin 3 → Fin 1
s₃₆ₗ2096 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2097: 路径 (12, 10, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2097 : Fin 3 → Fin 1
s₃₆ₗ2097 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2098: 路径 (12, 10, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2098 : Fin 3 → Fin 1
s₃₆ₗ2098 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2099: 路径 (12, 10, 6, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2099 : Fin 3 → Fin 1
s₃₆ₗ2099 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2100: 路径 (12, 10, 6, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2100 : Fin 3 → Fin 1
s₃₆ₗ2100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2101: 路径 (12, 10, 6, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2101 : Fin 3 → Fin 1
s₃₆ₗ2101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2102: 路径 (12, 10, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2102 : Fin 2 → Fin 1
s₃₆ₗ2102 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2103: 路径 (12, 10, 6, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2103 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2103 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2103 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2103 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2103 fzero fzero = refl
orth₃₆ₗ2103 fzero (fsuc fzero) = refl
orth₃₆ₗ2103 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2103 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2103 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2103 = line-bound≡ B₃₆ A₃₆ₗ2103 9 refl

--   叶 2104: 路径 (12, 10, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2104 : Fin 3 → Fin 1
s₃₆ₗ2104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2105: 路径 (12, 10, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2105 : Fin 3 → Fin 1
s₃₆ₗ2105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2106: 路径 (12, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2106 : Fin 3 → Fin 1
s₃₆ₗ2106 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2107: 路径 (12, 10, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2107 : Fin 3 → Fin 1
s₃₆ₗ2107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2108: 路径 (12, 10, 6, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2108 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2108 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2108 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2108 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2108 fzero fzero = refl
orth₃₆ₗ2108 fzero (fsuc fzero) = refl
orth₃₆ₗ2108 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2108 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2108 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2108 = line-bound≡ B₃₆ A₃₆ₗ2108 9 refl

--   叶 2109: 路径 (12, 10, 6, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2109 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2109 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2109 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2109 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2109 fzero fzero = refl
orth₃₆ₗ2109 fzero (fsuc fzero) = refl
orth₃₆ₗ2109 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2109 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2109 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2109 = line-bound≡ B₃₆ A₃₆ₗ2109 9 refl

--   叶 2110: 路径 (12, 10, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2110 : Fin 2 → Fin 1
s₃₆ₗ2110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2111: 路径 (12, 10, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2111 : Fin 3 → Fin 1
s₃₆ₗ2111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2112: 路径 (12, 10, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2112 : Fin 3 → Fin 1
s₃₆ₗ2112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2113: 路径 (12, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2113 : Fin 3 → Fin 1
s₃₆ₗ2113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2114: 路径 (12, 10, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2114 : Fin 3 → Fin 1
s₃₆ₗ2114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2115: 路径 (12, 10, 6, 5, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2115 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2115 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2115 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2115 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2115 fzero fzero = refl
orth₃₆ₗ2115 fzero (fsuc fzero) = refl
orth₃₆ₗ2115 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2115 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2115 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2115 = line-bound≡ B₃₆ A₃₆ₗ2115 9 refl

--   叶 2116: 路径 (12, 10, 6, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2116 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2116 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2116 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2116 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2116 fzero fzero = refl
orth₃₆ₗ2116 fzero (fsuc fzero) = refl
orth₃₆ₗ2116 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2116 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2116 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2116 = line-bound≡ B₃₆ A₃₆ₗ2116 9 refl

--   叶 2117: 路径 (12, 10, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2117 : Fin 3 → Fin 1
s₃₆ₗ2117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2118: 路径 (12, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2118 : Fin 3 → Fin 1
s₃₆ₗ2118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2119: 路径 (12, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2119 : Fin 3 → Fin 1
s₃₆ₗ2119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2120: 路径 (12, 10, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2120 : Fin 3 → Fin 1
s₃₆ₗ2120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2121: 路径 (12, 10, 6, 5, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2121 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2121 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2121 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2121 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2121 fzero fzero = refl
orth₃₆ₗ2121 fzero (fsuc fzero) = refl
orth₃₆ₗ2121 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2121 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2121 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2121 = line-bound≡ B₃₆ A₃₆ₗ2121 9 refl

--   叶 2122: 路径 (12, 10, 6, 5, 4, 3), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2122 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2122 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2122 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2122 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2122 fzero fzero = refl
orth₃₆ₗ2122 fzero (fsuc fzero) = refl
orth₃₆ₗ2122 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2122 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2122 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2122 = line-bound≡ B₃₆ A₃₆ₗ2122 9 refl

--   叶 2123: 路径 (12, 10, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2123 : Fin 2 → Fin 1
s₃₆ₗ2123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2124: 路径 (12, 10, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2124 : Fin 2 → Fin 1
s₃₆ₗ2124 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2125: 路径 (12, 10, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2125 : Fin 2 → Fin 1
s₃₆ₗ2125 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2126: 路径 (12, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2126 : Fin 3 → Fin 1
s₃₆ₗ2126 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2127: 路径 (12, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2127 : Fin 3 → Fin 1
s₃₆ₗ2127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2128: 路径 (12, 10, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2128 : Fin 3 → Fin 1
s₃₆ₗ2128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2129: 路径 (12, 10, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2129 : Fin 3 → Fin 1
s₃₆ₗ2129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2130: 路径 (12, 10, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2130 : Fin 3 → Fin 1
s₃₆ₗ2130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2131: 路径 (12, 10, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2131 : Fin 3 → Fin 1
s₃₆ₗ2131 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2132: 路径 (12, 10, 7, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2132 : Fin 3 → Fin 1
s₃₆ₗ2132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2133: 路径 (12, 10, 7, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2133 : Fin 3 → Fin 1
s₃₆ₗ2133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2134: 路径 (12, 10, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2134 : Fin 2 → Fin 1
s₃₆ₗ2134 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2135: 路径 (12, 10, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2135 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2135 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2135 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2135 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2135 fzero fzero = refl
orth₃₆ₗ2135 fzero (fsuc fzero) = refl
orth₃₆ₗ2135 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2135 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2135 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2135 = line-bound≡ B₃₆ A₃₆ₗ2135 9 refl

--   叶 2136: 路径 (12, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2136 : Fin 3 → Fin 1
s₃₆ₗ2136 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2137: 路径 (12, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2137 : Fin 3 → Fin 1
s₃₆ₗ2137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2138: 路径 (12, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2138 : Fin 3 → Fin 1
s₃₆ₗ2138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2139: 路径 (12, 10, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2139 : Fin 3 → Fin 1
s₃₆ₗ2139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2140: 路径 (12, 10, 7, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2140 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2140 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2140 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2140 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2140 fzero fzero = refl
orth₃₆ₗ2140 fzero (fsuc fzero) = refl
orth₃₆ₗ2140 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2140 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2140 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2140 = line-bound≡ B₃₆ A₃₆ₗ2140 9 refl

--   叶 2141: 路径 (12, 10, 7, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2141 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2141 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2141 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2141 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2141 fzero fzero = refl
orth₃₆ₗ2141 fzero (fsuc fzero) = refl
orth₃₆ₗ2141 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2141 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2141 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2141 = line-bound≡ B₃₆ A₃₆ₗ2141 9 refl

--   叶 2142: 路径 (12, 10, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2142 : Fin 2 → Fin 1
s₃₆ₗ2142 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2143: 路径 (12, 10, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2143 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2143 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2143 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2143 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2143 fzero fzero = refl
orth₃₆ₗ2143 fzero (fsuc fzero) = refl
orth₃₆ₗ2143 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2143 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2143 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2143 = line-bound≡ B₃₆ A₃₆ₗ2143 9 refl

--   叶 2144: 路径 (12, 10, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2144 : Fin 3 → Fin 1
s₃₆ₗ2144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2145: 路径 (12, 10, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2145 : Fin 3 → Fin 1
s₃₆ₗ2145 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2146: 路径 (12, 10, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2146 : Fin 3 → Fin 1
s₃₆ₗ2146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2147: 路径 (12, 10, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2147 : Fin 3 → Fin 1
s₃₆ₗ2147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2148: 路径 (12, 10, 7, 6, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2148 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2148 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2148 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2148 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2148 fzero fzero = refl
orth₃₆ₗ2148 fzero (fsuc fzero) = refl
orth₃₆ₗ2148 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2148 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2148 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2148 = line-bound≡ B₃₆ A₃₆ₗ2148 9 refl

--   叶 2149: 路径 (12, 10, 7, 6, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2149 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2149 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2149 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2149 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2149 fzero fzero = refl
orth₃₆ₗ2149 fzero (fsuc fzero) = refl
orth₃₆ₗ2149 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2149 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2149 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2149 = line-bound≡ B₃₆ A₃₆ₗ2149 9 refl

--   叶 2150: 路径 (12, 10, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2150 : Fin 3 → Fin 1
s₃₆ₗ2150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2151: 路径 (12, 10, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2151 : Fin 3 → Fin 1
s₃₆ₗ2151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2152: 路径 (12, 10, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2152 : Fin 3 → Fin 1
s₃₆ₗ2152 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2153: 路径 (12, 10, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2153 : Fin 3 → Fin 1
s₃₆ₗ2153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2154: 路径 (12, 10, 7, 6, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2154 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2154 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2154 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2154 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2154 fzero fzero = refl
orth₃₆ₗ2154 fzero (fsuc fzero) = refl
orth₃₆ₗ2154 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2154 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2154 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2154 = line-bound≡ B₃₆ A₃₆ₗ2154 9 refl

--   叶 2155: 路径 (12, 10, 7, 6, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2155 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2155 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2155 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2155 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2155 fzero fzero = refl
orth₃₆ₗ2155 fzero (fsuc fzero) = refl
orth₃₆ₗ2155 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2155 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2155 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2155 = line-bound≡ B₃₆ A₃₆ₗ2155 9 refl

--   叶 2156: 路径 (12, 10, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2156 : Fin 2 → Fin 1
s₃₆ₗ2156 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2157: 路径 (12, 10, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2157 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2157 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2157 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2157 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2157 fzero fzero = refl
orth₃₆ₗ2157 fzero (fsuc fzero) = refl
orth₃₆ₗ2157 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2157 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2157 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2157 = line-bound≡ B₃₆ A₃₆ₗ2157 9 refl

--   叶 2158: 路径 (12, 10, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2158 : Fin 2 → Fin 1
s₃₆ₗ2158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2159: 路径 (12, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2159 : Fin 2 → Fin 1
s₃₆ₗ2159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2160: 路径 (12, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2160 : Fin 3 → Fin 1
s₃₆ₗ2160 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2161: 路径 (12, 10, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2161 : Fin 3 → Fin 1
s₃₆ₗ2161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2162: 路径 (12, 10, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2162 : Fin 3 → Fin 1
s₃₆ₗ2162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2163: 路径 (12, 10, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2163 : Fin 3 → Fin 1
s₃₆ₗ2163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2164: 路径 (12, 10, 8, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2164 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2164 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2164 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2164 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2164 fzero fzero = refl
orth₃₆ₗ2164 fzero (fsuc fzero) = refl
orth₃₆ₗ2164 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2164 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2164 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2164 = line-bound≡ B₃₆ A₃₆ₗ2164 9 refl

--   叶 2165: 路径 (12, 10, 8, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2165 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2165 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2165 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2165 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2165 fzero fzero = refl
orth₃₆ₗ2165 fzero (fsuc fzero) = refl
orth₃₆ₗ2165 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2165 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2165 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2165 = line-bound≡ B₃₆ A₃₆ₗ2165 9 refl

--   叶 2166: 路径 (12, 10, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2166 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2166 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2166 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2166 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2166 fzero fzero = refl
orth₃₆ₗ2166 fzero (fsuc fzero) = refl
orth₃₆ₗ2166 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2166 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2166 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2166 = line-bound≡ B₃₆ A₃₆ₗ2166 9 refl

--   叶 2167: 路径 (12, 10, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2167 : Fin 3 → Fin 1
s₃₆ₗ2167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2168: 路径 (12, 10, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2168 : Fin 3 → Fin 1
s₃₆ₗ2168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2169: 路径 (12, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2169 : Fin 3 → Fin 1
s₃₆ₗ2169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2170: 路径 (12, 10, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2170 : Fin 3 → Fin 1
s₃₆ₗ2170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2171: 路径 (12, 10, 8, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2171 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2171 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2171 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2171 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2171 fzero fzero = refl
orth₃₆ₗ2171 fzero (fsuc fzero) = refl
orth₃₆ₗ2171 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2171 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2171 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2171 = line-bound≡ B₃₆ A₃₆ₗ2171 9 refl

--   叶 2172: 路径 (12, 10, 8, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2172 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2172 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2172 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2172 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2172 fzero fzero = refl
orth₃₆ₗ2172 fzero (fsuc fzero) = refl
orth₃₆ₗ2172 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2172 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2172 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2172 = line-bound≡ B₃₆ A₃₆ₗ2172 9 refl

--   叶 2173: 路径 (12, 10, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2173 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2173 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2173 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2173 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2173 fzero fzero = refl
orth₃₆ₗ2173 fzero (fsuc fzero) = refl
orth₃₆ₗ2173 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2173 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2173 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2173 = line-bound≡ B₃₆ A₃₆ₗ2173 9 refl

--   叶 2174: 路径 (12, 10, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2174 : Fin 2 → Fin 1
s₃₆ₗ2174 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2175: 路径 (12, 10, 8, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2175 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2175 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2175 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2175 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2175 fzero fzero = refl
orth₃₆ₗ2175 fzero (fsuc fzero) = refl
orth₃₆ₗ2175 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2175 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2175 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2175 = line-bound≡ B₃₆ A₃₆ₗ2175 9 refl

--   叶 2176: 路径 (12, 10, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2176 : Fin 3 → Fin 1
s₃₆ₗ2176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2177: 路径 (12, 10, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2177 : Fin 3 → Fin 1
s₃₆ₗ2177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2178: 路径 (12, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2178 : Fin 3 → Fin 1
s₃₆ₗ2178 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2179: 路径 (12, 10, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2179 : Fin 3 → Fin 1
s₃₆ₗ2179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2180: 路径 (12, 10, 8, 7, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2180 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2180 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2180 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2180 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2180 fzero fzero = refl
orth₃₆ₗ2180 fzero (fsuc fzero) = refl
orth₃₆ₗ2180 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2180 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2180 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2180 = line-bound≡ B₃₆ A₃₆ₗ2180 9 refl

--   叶 2181: 路径 (12, 10, 8, 7, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2181 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2181 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2181 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2181 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2181 fzero fzero = refl
orth₃₆ₗ2181 fzero (fsuc fzero) = refl
orth₃₆ₗ2181 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2181 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2181 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2181 = line-bound≡ B₃₆ A₃₆ₗ2181 9 refl

--   叶 2182: 路径 (12, 10, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2182 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2182 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2182 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2182 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2182 fzero fzero = refl
orth₃₆ₗ2182 fzero (fsuc fzero) = refl
orth₃₆ₗ2182 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2182 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2182 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2182 = line-bound≡ B₃₆ A₃₆ₗ2182 9 refl

--   叶 2183: 路径 (12, 10, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2183 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2183 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2183 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2183 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2183 fzero fzero = refl
orth₃₆ₗ2183 fzero (fsuc fzero) = refl
orth₃₆ₗ2183 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2183 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2183 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2183 = line-bound≡ B₃₆ A₃₆ₗ2183 9 refl

--   叶 2184: 路径 (12, 10, 8, 7, 6), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2184 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2184 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2184 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2184 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2184 fzero fzero = refl
orth₃₆ₗ2184 fzero (fsuc fzero) = refl
orth₃₆ₗ2184 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2184 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2184 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2184 = line-bound≡ B₃₆ A₃₆ₗ2184 9 refl

--   叶 2185: 路径 (12, 10, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2185 : Fin 2 → Fin 1
s₃₆ₗ2185 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2186: 路径 (12, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2186 : Fin 2 → Fin 1
s₃₆ₗ2186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2187: 路径 (12, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2187 : Fin 3 → Fin 1
s₃₆ₗ2187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2188: 路径 (12, 10, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2188 : Fin 3 → Fin 1
s₃₆ₗ2188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2189: 路径 (12, 10, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2189 : Fin 3 → Fin 1
s₃₆ₗ2189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2190: 路径 (12, 10, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2190 : Fin 3 → Fin 1
s₃₆ₗ2190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2191: 路径 (12, 10, 9, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2191 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2191 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2191 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2191 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2191 fzero fzero = refl
orth₃₆ₗ2191 fzero (fsuc fzero) = refl
orth₃₆ₗ2191 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2191 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2191 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2191 = line-bound≡ B₃₆ A₃₆ₗ2191 9 refl

--   叶 2192: 路径 (12, 10, 9, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2192 : Fin 3 → Fin 1
s₃₆ₗ2192 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2193: 路径 (12, 10, 9, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2193 : Fin 3 → Fin 1
s₃₆ₗ2193 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2194: 路径 (12, 10, 9, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2194 : Fin 3 → Fin 1
s₃₆ₗ2194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2195: 路径 (12, 10, 9, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2195 : Fin 3 → Fin 1
s₃₆ₗ2195 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2196: 路径 (12, 10, 9, 3, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2196 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2196 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2196 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2196 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2196 fzero fzero = refl
orth₃₆ₗ2196 fzero (fsuc fzero) = refl
orth₃₆ₗ2196 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2196 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2196 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2196 = line-bound≡ B₃₆ A₃₆ₗ2196 9 refl

--   叶 2197: 路径 (12, 10, 9, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2197 : Fin 2 → Fin 1
s₃₆ₗ2197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2198: 路径 (12, 10, 9, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2198 : Fin 3 → Fin 1
s₃₆ₗ2198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2199: 路径 (12, 10, 9, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2199 : Fin 3 → Fin 1
s₃₆ₗ2199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2200: 路径 (12, 10, 9, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2200 : Fin 3 → Fin 1
s₃₆ₗ2200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2201: 路径 (12, 10, 9, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2201 : Fin 3 → Fin 1
s₃₆ₗ2201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2202: 路径 (12, 10, 9, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2202 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2202 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2202 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2202 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2202 fzero fzero = refl
orth₃₆ₗ2202 fzero (fsuc fzero) = refl
orth₃₆ₗ2202 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2202 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2202 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2202 = line-bound≡ B₃₆ A₃₆ₗ2202 9 refl

--   叶 2203: 路径 (12, 10, 9, 4, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2203 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2203 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2203 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2203 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2203 fzero fzero = refl
orth₃₆ₗ2203 fzero (fsuc fzero) = refl
orth₃₆ₗ2203 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2203 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2203 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2203 = line-bound≡ B₃₆ A₃₆ₗ2203 9 refl

--   叶 2204: 路径 (12, 10, 9, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2204 : Fin 2 → Fin 1
s₃₆ₗ2204 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2205: 路径 (12, 10, 9, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2205 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2205 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2205 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2205 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2205 fzero fzero = refl
orth₃₆ₗ2205 fzero (fsuc fzero) = refl
orth₃₆ₗ2205 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2205 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2205 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2205 = line-bound≡ B₃₆ A₃₆ₗ2205 9 refl

--   叶 2206: 路径 (12, 10, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2206 : Fin 3 → Fin 1
s₃₆ₗ2206 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2207: 路径 (12, 10, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2207 : Fin 3 → Fin 1
s₃₆ₗ2207 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2208: 路径 (12, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2208 : Fin 3 → Fin 1
s₃₆ₗ2208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2209: 路径 (12, 10, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2209 : Fin 3 → Fin 1
s₃₆ₗ2209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2210: 路径 (12, 10, 9, 6, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2210 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2210 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2210 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2210 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2210 fzero fzero = refl
orth₃₆ₗ2210 fzero (fsuc fzero) = refl
orth₃₆ₗ2210 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2210 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2210 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2210 = line-bound≡ B₃₆ A₃₆ₗ2210 9 refl

--   叶 2211: 路径 (12, 10, 9, 6, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2211 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2211 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2211 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2211 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2211 fzero fzero = refl
orth₃₆ₗ2211 fzero (fsuc fzero) = refl
orth₃₆ₗ2211 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2211 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2211 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2211 = line-bound≡ B₃₆ A₃₆ₗ2211 9 refl

--   叶 2212: 路径 (12, 10, 9, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2212 : Fin 3 → Fin 1
s₃₆ₗ2212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2213: 路径 (12, 10, 9, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2213 : Fin 3 → Fin 1
s₃₆ₗ2213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2214: 路径 (12, 10, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2214 : Fin 3 → Fin 1
s₃₆ₗ2214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2215: 路径 (12, 10, 9, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2215 : Fin 3 → Fin 1
s₃₆ₗ2215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2216: 路径 (12, 10, 9, 6, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2216 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2216 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2216 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2216 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2216 fzero fzero = refl
orth₃₆ₗ2216 fzero (fsuc fzero) = refl
orth₃₆ₗ2216 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2216 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2216 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2216 = line-bound≡ B₃₆ A₃₆ₗ2216 9 refl

--   叶 2217: 路径 (12, 10, 9, 6, 4, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2217 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2217 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2217 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2217 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2217 fzero fzero = refl
orth₃₆ₗ2217 fzero (fsuc fzero) = refl
orth₃₆ₗ2217 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2217 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2217 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2217 = line-bound≡ B₃₆ A₃₆ₗ2217 9 refl

--   叶 2218: 路径 (12, 10, 9, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2218 : Fin 2 → Fin 1
s₃₆ₗ2218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2219: 路径 (12, 10, 9, 6, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2219 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2219 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2219 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2219 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2219 fzero fzero = refl
orth₃₆ₗ2219 fzero (fsuc fzero) = refl
orth₃₆ₗ2219 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2219 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2219 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2219 = line-bound≡ B₃₆ A₃₆ₗ2219 9 refl

--   叶 2220: 路径 (12, 10, 9, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2220 : Fin 2 → Fin 1
s₃₆ₗ2220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2221: 路径 (12, 10, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2221 : Fin 3 → Fin 1
s₃₆ₗ2221 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2222: 路径 (12, 10, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2222 : Fin 3 → Fin 1
s₃₆ₗ2222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2223: 路径 (12, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2223 : Fin 3 → Fin 1
s₃₆ₗ2223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2224: 路径 (12, 10, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2224 : Fin 3 → Fin 1
s₃₆ₗ2224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2225: 路径 (12, 10, 9, 7, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2225 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2225 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2225 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2225 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2225 fzero fzero = refl
orth₃₆ₗ2225 fzero (fsuc fzero) = refl
orth₃₆ₗ2225 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2225 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2225 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2225 = line-bound≡ B₃₆ A₃₆ₗ2225 9 refl

--   叶 2226: 路径 (12, 10, 9, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2226 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2226 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2226 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2226 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2226 fzero fzero = refl
orth₃₆ₗ2226 fzero (fsuc fzero) = refl
orth₃₆ₗ2226 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2226 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2226 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2226 = line-bound≡ B₃₆ A₃₆ₗ2226 9 refl

--   叶 2227: 路径 (12, 10, 9, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2227 : Fin 3 → Fin 1
s₃₆ₗ2227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2228: 路径 (12, 10, 9, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2228 : Fin 3 → Fin 1
s₃₆ₗ2228 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2229: 路径 (12, 10, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2229 : Fin 3 → Fin 1
s₃₆ₗ2229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2230: 路径 (12, 10, 9, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2230 : Fin 3 → Fin 1
s₃₆ₗ2230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2231: 路径 (12, 10, 9, 7, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2231 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2231 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2231 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2231 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2231 fzero fzero = refl
orth₃₆ₗ2231 fzero (fsuc fzero) = refl
orth₃₆ₗ2231 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2231 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2231 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2231 = line-bound≡ B₃₆ A₃₆ₗ2231 9 refl

--   叶 2232: 路径 (12, 10, 9, 7, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2232 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2232 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2232 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2232 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2232 fzero fzero = refl
orth₃₆ₗ2232 fzero (fsuc fzero) = refl
orth₃₆ₗ2232 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2232 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2232 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2232 = line-bound≡ B₃₆ A₃₆ₗ2232 9 refl

--   叶 2233: 路径 (12, 10, 9, 7, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2233 : Fin 2 → Fin 1
s₃₆ₗ2233 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2234: 路径 (12, 10, 9, 7, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2234 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2234 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2234 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2234 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2234 fzero fzero = refl
orth₃₆ₗ2234 fzero (fsuc fzero) = refl
orth₃₆ₗ2234 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2234 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2234 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2234 = line-bound≡ B₃₆ A₃₆ₗ2234 9 refl

--   叶 2235: 路径 (12, 10, 9, 7, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2235 : Fin 3 → Fin 1
s₃₆ₗ2235 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2236: 路径 (12, 10, 9, 7, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2236 : Fin 3 → Fin 1
s₃₆ₗ2236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2237: 路径 (12, 10, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2237 : Fin 3 → Fin 1
s₃₆ₗ2237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2238: 路径 (12, 10, 9, 7, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2238 : Fin 3 → Fin 1
s₃₆ₗ2238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2239: 路径 (12, 10, 9, 7, 6, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2239 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2239 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2239 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2239 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2239 fzero fzero = refl
orth₃₆ₗ2239 fzero (fsuc fzero) = refl
orth₃₆ₗ2239 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2239 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2239 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2239 = line-bound≡ B₃₆ A₃₆ₗ2239 9 refl

--   叶 2240: 路径 (12, 10, 9, 7, 6, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2240 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2240 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2240 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2240 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2240 fzero fzero = refl
orth₃₆ₗ2240 fzero (fsuc fzero) = refl
orth₃₆ₗ2240 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2240 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2240 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2240 = line-bound≡ B₃₆ A₃₆ₗ2240 9 refl

--   叶 2241: 路径 (12, 10, 9, 7, 6, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2241 : Fin 3 → Fin 1
s₃₆ₗ2241 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2242: 路径 (12, 10, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2242 : Fin 3 → Fin 1
s₃₆ₗ2242 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2243: 路径 (12, 10, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2243 : Fin 3 → Fin 1
s₃₆ₗ2243 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2244: 路径 (12, 10, 9, 7, 6, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2244 : Fin 3 → Fin 1
s₃₆ₗ2244 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2245: 路径 (12, 10, 9, 7, 6, 4, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2245 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2245 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2245 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2245 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2245 fzero fzero = refl
orth₃₆ₗ2245 fzero (fsuc fzero) = refl
orth₃₆ₗ2245 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2245 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2245 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2245 = line-bound≡ B₃₆ A₃₆ₗ2245 9 refl

--   叶 2246: 路径 (12, 10, 9, 7, 6, 4, 3), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2246 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2246 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2246 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2246 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2246 fzero fzero = refl
orth₃₆ₗ2246 fzero (fsuc fzero) = refl
orth₃₆ₗ2246 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2246 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2246 = line-bound≡ B₃₆ A₃₆ₗ2246 9 refl

--   叶 2247: 路径 (12, 10, 9, 7, 6, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2247 : Fin 2 → Fin 1
s₃₆ₗ2247 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2248: 路径 (12, 10, 9, 7, 6, 5), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2248 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2248 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2248 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2248 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2248 fzero fzero = refl
orth₃₆ₗ2248 fzero (fsuc fzero) = refl
orth₃₆ₗ2248 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2248 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2248 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2248 = line-bound≡ B₃₆ A₃₆ₗ2248 9 refl

--   叶 2249: 路径 (12, 10, 9, 7, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2249 : Fin 2 → Fin 1
s₃₆ₗ2249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2250: 路径 (12, 10, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2250 : Fin 2 → Fin 1
s₃₆ₗ2250 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2251: 路径 (12, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2251 : Fin 3 → Fin 1
s₃₆ₗ2251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2252: 路径 (12, 10, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2252 : Fin 3 → Fin 1
s₃₆ₗ2252 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2253: 路径 (12, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2253 : Fin 3 → Fin 1
s₃₆ₗ2253 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2254: 路径 (12, 10, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2254 : Fin 3 → Fin 1
s₃₆ₗ2254 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2255: 路径 (12, 10, 9, 8, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2255 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2255 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2255 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2255 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2255 fzero fzero = refl
orth₃₆ₗ2255 fzero (fsuc fzero) = refl
orth₃₆ₗ2255 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2255 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2255 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2255 = line-bound≡ B₃₆ A₃₆ₗ2255 9 refl

--   叶 2256: 路径 (12, 10, 9, 8, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2256 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2256 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2256 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2256 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2256 fzero fzero = refl
orth₃₆ₗ2256 fzero (fsuc fzero) = refl
orth₃₆ₗ2256 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2256 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2256 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2256 = line-bound≡ B₃₆ A₃₆ₗ2256 9 refl

--   叶 2257: 路径 (12, 10, 9, 8, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2257 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2257 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2257 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2257 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2257 fzero fzero = refl
orth₃₆ₗ2257 fzero (fsuc fzero) = refl
orth₃₆ₗ2257 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2257 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2257 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2257 = line-bound≡ B₃₆ A₃₆ₗ2257 9 refl

--   叶 2258: 路径 (12, 10, 9, 8, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2258 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2258 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2258 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2258 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2258 fzero fzero = refl
orth₃₆ₗ2258 fzero (fsuc fzero) = refl
orth₃₆ₗ2258 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2258 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2258 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2258 = line-bound≡ B₃₆ A₃₆ₗ2258 9 refl

--   叶 2259: 路径 (12, 10, 9, 8, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2259 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2259 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2259 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2259 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2259 fzero fzero = refl
orth₃₆ₗ2259 fzero (fsuc fzero) = refl
orth₃₆ₗ2259 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2259 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2259 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2259 = line-bound≡ B₃₆ A₃₆ₗ2259 9 refl

--   叶 2260: 路径 (12, 10, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2260 : Fin 3 → Fin 1
s₃₆ₗ2260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2261: 路径 (12, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2261 : Fin 3 → Fin 1
s₃₆ₗ2261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2262: 路径 (12, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2262 : Fin 3 → Fin 1
s₃₆ₗ2262 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2263: 路径 (12, 10, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2263 : Fin 3 → Fin 1
s₃₆ₗ2263 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2264: 路径 (12, 10, 9, 8, 7, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2264 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2264 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2264 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2264 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2264 fzero fzero = refl
orth₃₆ₗ2264 fzero (fsuc fzero) = refl
orth₃₆ₗ2264 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2264 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2264 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2264 = line-bound≡ B₃₆ A₃₆ₗ2264 9 refl

--   叶 2265: 路径 (12, 10, 9, 8, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2265 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2265 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2265 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2265 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2265 fzero fzero = refl
orth₃₆ₗ2265 fzero (fsuc fzero) = refl
orth₃₆ₗ2265 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2265 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2265 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2265 = line-bound≡ B₃₆ A₃₆ₗ2265 9 refl

--   叶 2266: 路径 (12, 10, 9, 8, 7, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2266 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2266 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2266 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2266 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2266 fzero fzero = refl
orth₃₆ₗ2266 fzero (fsuc fzero) = refl
orth₃₆ₗ2266 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2266 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2266 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2266 = line-bound≡ B₃₆ A₃₆ₗ2266 9 refl

--   叶 2267: 路径 (12, 10, 9, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2267 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2267 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2267 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2267 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2267 fzero fzero = refl
orth₃₆ₗ2267 fzero (fsuc fzero) = refl
orth₃₆ₗ2267 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2267 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2267 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2267 = line-bound≡ B₃₆ A₃₆ₗ2267 9 refl

--   叶 2268: 路径 (12, 10, 9, 8, 7, 6), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2268 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2268 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2268 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2268 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2268 fzero fzero = refl
orth₃₆ₗ2268 fzero (fsuc fzero) = refl
orth₃₆ₗ2268 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2268 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2268 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2268 = line-bound≡ B₃₆ A₃₆ₗ2268 9 refl

--   叶 2269: 路径 (12, 10, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2269 : Fin 2 → Fin 1
s₃₆ₗ2269 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2270: 路径 (12, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2270 : Fin 2 → Fin 1
s₃₆ₗ2270 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2271: 路径 (12, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2271 : Fin 2 → Fin 1
s₃₆ₗ2271 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2272: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₆ₗ2272 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₆ₚ10 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2272 fzero fzero = refl
orth₃₆ₗ2272 fzero (fsuc fzero) = refl
orth₃₆ₗ2272 (fsuc fzero) fzero = refl
orth₃₆ₗ2272 (fsuc fzero) (fsuc fzero) = refl

--   叶 2273: 路径 (12, 11, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2273 : Fin 3 → Fin 1
s₃₆ₗ2273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2274: 路径 (12, 11, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2274 : Fin 3 → Fin 1
s₃₆ₗ2274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2275: 路径 (12, 11, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2275 : Fin 3 → Fin 1
s₃₆ₗ2275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2276: 路径 (12, 11, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2276 : Fin 3 → Fin 1
s₃₆ₗ2276 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2277: 路径 (12, 11, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2277 : Fin 3 → Fin 1
s₃₆ₗ2277 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2278: 路径 (12, 11, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2278 : Fin 3 → Fin 1
s₃₆ₗ2278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2279: 路径 (12, 11, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2279 : Fin 3 → Fin 1
s₃₆ₗ2279 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2280: 路径 (12, 11, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2280 : Fin 3 → Fin 1
s₃₆ₗ2280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2281: 路径 (12, 11, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2281 : Fin 2 → Fin 1
s₃₆ₗ2281 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2282: 路径 (12, 11, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2282 : Fin 3 → Fin 1
s₃₆ₗ2282 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2283: 路径 (12, 11, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2283 : Fin 3 → Fin 1
s₃₆ₗ2283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2284: 路径 (12, 11, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2284 : Fin 3 → Fin 1
s₃₆ₗ2284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2285: 路径 (12, 11, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2285 : Fin 3 → Fin 1
s₃₆ₗ2285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2286: 路径 (12, 11, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2286 : Fin 3 → Fin 1
s₃₆ₗ2286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2287: 路径 (12, 11, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2287 : Fin 3 → Fin 1
s₃₆ₗ2287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2288: 路径 (12, 11, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2288 : Fin 3 → Fin 1
s₃₆ₗ2288 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2289: 路径 (12, 11, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2289 : Fin 3 → Fin 1
s₃₆ₗ2289 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2290: 路径 (12, 11, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2290 : Fin 2 → Fin 1
s₃₆ₗ2290 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2291: 路径 (12, 11, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2291 : Fin 2 → Fin 1
s₃₆ₗ2291 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2292: 路径 (12, 11, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2292 : Fin 3 → Fin 1
s₃₆ₗ2292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2293: 路径 (12, 11, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2293 : Fin 3 → Fin 1
s₃₆ₗ2293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2294: 路径 (12, 11, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2294 : Fin 3 → Fin 1
s₃₆ₗ2294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2295: 路径 (12, 11, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2295 : Fin 3 → Fin 1
s₃₆ₗ2295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2296: 路径 (12, 11, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2296 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2296 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2296 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2296 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2296 fzero fzero = refl
orth₃₆ₗ2296 fzero (fsuc fzero) = refl
orth₃₆ₗ2296 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2296 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2296 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2296 = line-bound≡ B₃₆ A₃₆ₗ2296 9 refl

--   叶 2297: 路径 (12, 11, 4, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2297 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2297 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2297 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2297 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2297 fzero fzero = refl
orth₃₆ₗ2297 fzero (fsuc fzero) = refl
orth₃₆ₗ2297 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2297 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2297 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2297 = line-bound≡ B₃₆ A₃₆ₗ2297 9 refl

--   叶 2298: 路径 (12, 11, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2298 : Fin 2 → Fin 1
s₃₆ₗ2298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2299: 路径 (12, 11, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2299 : Fin 3 → Fin 1
s₃₆ₗ2299 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2300: 路径 (12, 11, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2300 : Fin 3 → Fin 1
s₃₆ₗ2300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2301: 路径 (12, 11, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2301 : Fin 3 → Fin 1
s₃₆ₗ2301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2302: 路径 (12, 11, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2302 : Fin 3 → Fin 1
s₃₆ₗ2302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2303: 路径 (12, 11, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2303 : Fin 3 → Fin 1
s₃₆ₗ2303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2304: 路径 (12, 11, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2304 : Fin 3 → Fin 1
s₃₆ₗ2304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2305: 路径 (12, 11, 5, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2305 : Fin 3 → Fin 1
s₃₆ₗ2305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2306: 路径 (12, 11, 5, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2306 : Fin 3 → Fin 1
s₃₆ₗ2306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2307: 路径 (12, 11, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2307 : Fin 2 → Fin 1
s₃₆ₗ2307 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2308: 路径 (12, 11, 5, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2308 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2308 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2308 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2308 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2308 fzero fzero = refl
orth₃₆ₗ2308 fzero (fsuc fzero) = refl
orth₃₆ₗ2308 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2308 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2308 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2308 = line-bound≡ B₃₆ A₃₆ₗ2308 9 refl

--   叶 2309: 路径 (12, 11, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2309 : Fin 3 → Fin 1
s₃₆ₗ2309 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2310: 路径 (12, 11, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2310 : Fin 3 → Fin 1
s₃₆ₗ2310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2311: 路径 (12, 11, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2311 : Fin 3 → Fin 1
s₃₆ₗ2311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2312: 路径 (12, 11, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2312 : Fin 3 → Fin 1
s₃₆ₗ2312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2313: 路径 (12, 11, 5, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2313 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2313 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2313 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2313 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2313 fzero fzero = refl
orth₃₆ₗ2313 fzero (fsuc fzero) = refl
orth₃₆ₗ2313 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2313 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2313 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2313 = line-bound≡ B₃₆ A₃₆ₗ2313 9 refl

--   叶 2314: 路径 (12, 11, 5, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2314 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2314 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2314 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2314 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2314 fzero fzero = refl
orth₃₆ₗ2314 fzero (fsuc fzero) = refl
orth₃₆ₗ2314 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2314 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2314 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2314 = line-bound≡ B₃₆ A₃₆ₗ2314 9 refl

--   叶 2315: 路径 (12, 11, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2315 : Fin 2 → Fin 1
s₃₆ₗ2315 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2316: 路径 (12, 11, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2316 : Fin 2 → Fin 1
s₃₆ₗ2316 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2317: 路径 (12, 11, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2317 : Fin 3 → Fin 1
s₃₆ₗ2317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2318: 路径 (12, 11, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2318 : Fin 3 → Fin 1
s₃₆ₗ2318 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2319: 路径 (12, 11, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2319 : Fin 3 → Fin 1
s₃₆ₗ2319 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2320: 路径 (12, 11, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2320 : Fin 3 → Fin 1
s₃₆ₗ2320 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2321: 路径 (12, 11, 6, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2321 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2321 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2321 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2321 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2321 fzero fzero = refl
orth₃₆ₗ2321 fzero (fsuc fzero) = refl
orth₃₆ₗ2321 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2321 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2321 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2321 = line-bound≡ B₃₆ A₃₆ₗ2321 9 refl

--   叶 2322: 路径 (12, 11, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2322 : Fin 3 → Fin 1
s₃₆ₗ2322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2323: 路径 (12, 11, 6, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2323 : Fin 3 → Fin 1
s₃₆ₗ2323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2324: 路径 (12, 11, 6, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2324 : Fin 3 → Fin 1
s₃₆ₗ2324 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2325: 路径 (12, 11, 6, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2325 : Fin 3 → Fin 1
s₃₆ₗ2325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2326: 路径 (12, 11, 6, 3, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2326 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2326 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2326 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2326 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2326 fzero fzero = refl
orth₃₆ₗ2326 fzero (fsuc fzero) = refl
orth₃₆ₗ2326 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2326 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2326 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2326 = line-bound≡ B₃₆ A₃₆ₗ2326 9 refl

--   叶 2327: 路径 (12, 11, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2327 : Fin 2 → Fin 1
s₃₆ₗ2327 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2328: 路径 (12, 11, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2328 : Fin 3 → Fin 1
s₃₆ₗ2328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2329: 路径 (12, 11, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2329 : Fin 3 → Fin 1
s₃₆ₗ2329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2330: 路径 (12, 11, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2330 : Fin 3 → Fin 1
s₃₆ₗ2330 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2331: 路径 (12, 11, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2331 : Fin 3 → Fin 1
s₃₆ₗ2331 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2332: 路径 (12, 11, 6, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2332 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2332 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2332 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2332 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2332 fzero fzero = refl
orth₃₆ₗ2332 fzero (fsuc fzero) = refl
orth₃₆ₗ2332 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2332 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2332 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2332 = line-bound≡ B₃₆ A₃₆ₗ2332 9 refl

--   叶 2333: 路径 (12, 11, 6, 4, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2333 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2333 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2333 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2333 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2333 fzero fzero = refl
orth₃₆ₗ2333 fzero (fsuc fzero) = refl
orth₃₆ₗ2333 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2333 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2333 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2333 = line-bound≡ B₃₆ A₃₆ₗ2333 9 refl

--   叶 2334: 路径 (12, 11, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2334 : Fin 2 → Fin 1
s₃₆ₗ2334 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2335: 路径 (12, 11, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2335 : Fin 3 → Fin 1
s₃₆ₗ2335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2336: 路径 (12, 11, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2336 : Fin 3 → Fin 1
s₃₆ₗ2336 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2337: 路径 (12, 11, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2337 : Fin 3 → Fin 1
s₃₆ₗ2337 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2338: 路径 (12, 11, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2338 : Fin 3 → Fin 1
s₃₆ₗ2338 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2339: 路径 (12, 11, 6, 5, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2339 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2339 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2339 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2339 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2339 fzero fzero = refl
orth₃₆ₗ2339 fzero (fsuc fzero) = refl
orth₃₆ₗ2339 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2339 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2339 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2339 = line-bound≡ B₃₆ A₃₆ₗ2339 9 refl

--   叶 2340: 路径 (12, 11, 6, 5, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2340 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2340 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2340 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2340 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2340 fzero fzero = refl
orth₃₆ₗ2340 fzero (fsuc fzero) = refl
orth₃₆ₗ2340 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2340 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2340 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2340 = line-bound≡ B₃₆ A₃₆ₗ2340 9 refl

--   叶 2341: 路径 (12, 11, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2341 : Fin 3 → Fin 1
s₃₆ₗ2341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2342: 路径 (12, 11, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2342 : Fin 3 → Fin 1
s₃₆ₗ2342 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2343: 路径 (12, 11, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2343 : Fin 3 → Fin 1
s₃₆ₗ2343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2344: 路径 (12, 11, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2344 : Fin 3 → Fin 1
s₃₆ₗ2344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2345: 路径 (12, 11, 6, 5, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2345 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2345 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2345 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2345 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2345 fzero fzero = refl
orth₃₆ₗ2345 fzero (fsuc fzero) = refl
orth₃₆ₗ2345 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2345 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2345 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2345 = line-bound≡ B₃₆ A₃₆ₗ2345 9 refl

--   叶 2346: 路径 (12, 11, 6, 5, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2346 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2346 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2346 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2346 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2346 fzero fzero = refl
orth₃₆ₗ2346 fzero (fsuc fzero) = refl
orth₃₆ₗ2346 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2346 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2346 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2346 = line-bound≡ B₃₆ A₃₆ₗ2346 9 refl

--   叶 2347: 路径 (12, 11, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2347 : Fin 2 → Fin 1
s₃₆ₗ2347 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2348: 路径 (12, 11, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2348 : Fin 2 → Fin 1
s₃₆ₗ2348 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2349: 路径 (12, 11, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2349 : Fin 2 → Fin 1
s₃₆ₗ2349 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2350: 路径 (12, 11, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2350 : Fin 3 → Fin 1
s₃₆ₗ2350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2351: 路径 (12, 11, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2351 : Fin 3 → Fin 1
s₃₆ₗ2351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2352: 路径 (12, 11, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2352 : Fin 3 → Fin 1
s₃₆ₗ2352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2353: 路径 (12, 11, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2353 : Fin 3 → Fin 1
s₃₆ₗ2353 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2354: 路径 (12, 11, 7, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2354 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2354 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2354 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2354 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2354 fzero fzero = refl
orth₃₆ₗ2354 fzero (fsuc fzero) = refl
orth₃₆ₗ2354 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2354 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2354 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2354 = line-bound≡ B₃₆ A₃₆ₗ2354 9 refl

--   叶 2355: 路径 (12, 11, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2355 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2355 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2355 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2355 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2355 fzero fzero = refl
orth₃₆ₗ2355 fzero (fsuc fzero) = refl
orth₃₆ₗ2355 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2355 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2355 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2355 = line-bound≡ B₃₆ A₃₆ₗ2355 9 refl

--   叶 2356: 路径 (12, 11, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2356 : Fin 3 → Fin 1
s₃₆ₗ2356 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2357: 路径 (12, 11, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2357 : Fin 3 → Fin 1
s₃₆ₗ2357 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2358: 路径 (12, 11, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2358 : Fin 3 → Fin 1
s₃₆ₗ2358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2359: 路径 (12, 11, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2359 : Fin 3 → Fin 1
s₃₆ₗ2359 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2360: 路径 (12, 11, 7, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2360 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2360 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2360 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2360 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2360 fzero fzero = refl
orth₃₆ₗ2360 fzero (fsuc fzero) = refl
orth₃₆ₗ2360 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2360 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2360 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2360 = line-bound≡ B₃₆ A₃₆ₗ2360 9 refl

--   叶 2361: 路径 (12, 11, 7, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2361 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2361 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2361 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2361 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2361 fzero fzero = refl
orth₃₆ₗ2361 fzero (fsuc fzero) = refl
orth₃₆ₗ2361 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2361 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2361 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2361 = line-bound≡ B₃₆ A₃₆ₗ2361 9 refl

--   叶 2362: 路径 (12, 11, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2362 : Fin 2 → Fin 1
s₃₆ₗ2362 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2363: 路径 (12, 11, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2363 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2363 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2363 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2363 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2363 fzero fzero = refl
orth₃₆ₗ2363 fzero (fsuc fzero) = refl
orth₃₆ₗ2363 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2363 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2363 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2363 = line-bound≡ B₃₆ A₃₆ₗ2363 9 refl

--   叶 2364: 路径 (12, 11, 7, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2364 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2364 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2364 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2364 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2364 fzero fzero = refl
orth₃₆ₗ2364 fzero (fsuc fzero) = refl
orth₃₆ₗ2364 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2364 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2364 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2364 = line-bound≡ B₃₆ A₃₆ₗ2364 9 refl

--   叶 2365: 路径 (12, 11, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2365 : Fin 2 → Fin 1
s₃₆ₗ2365 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2366: 路径 (12, 11, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2366 : Fin 3 → Fin 1
s₃₆ₗ2366 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2367: 路径 (12, 11, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2367 : Fin 3 → Fin 1
s₃₆ₗ2367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2368: 路径 (12, 11, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2368 : Fin 3 → Fin 1
s₃₆ₗ2368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2369: 路径 (12, 11, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2369 : Fin 3 → Fin 1
s₃₆ₗ2369 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2370: 路径 (12, 11, 8, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2370 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2370 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2370 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2370 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2370 fzero fzero = refl
orth₃₆ₗ2370 fzero (fsuc fzero) = refl
orth₃₆ₗ2370 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2370 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2370 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2370 = line-bound≡ B₃₆ A₃₆ₗ2370 9 refl

--   叶 2371: 路径 (12, 11, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2371 : Fin 3 → Fin 1
s₃₆ₗ2371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2372: 路径 (12, 11, 8, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2372 : Fin 3 → Fin 1
s₃₆ₗ2372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2373: 路径 (12, 11, 8, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2373 : Fin 3 → Fin 1
s₃₆ₗ2373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2374: 路径 (12, 11, 8, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2374 : Fin 3 → Fin 1
s₃₆ₗ2374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2375: 路径 (12, 11, 8, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2375 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2375 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2375 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2375 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2375 fzero fzero = refl
orth₃₆ₗ2375 fzero (fsuc fzero) = refl
orth₃₆ₗ2375 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2375 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2375 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2375 = line-bound≡ B₃₆ A₃₆ₗ2375 9 refl

--   叶 2376: 路径 (12, 11, 8, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2376 : Fin 2 → Fin 1
s₃₆ₗ2376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2377: 路径 (12, 11, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2377 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2377 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2377 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2377 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2377 fzero fzero = refl
orth₃₆ₗ2377 fzero (fsuc fzero) = refl
orth₃₆ₗ2377 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2377 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2377 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2377 = line-bound≡ B₃₆ A₃₆ₗ2377 9 refl

--   叶 2378: 路径 (12, 11, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2378 : Fin 3 → Fin 1
s₃₆ₗ2378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2379: 路径 (12, 11, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2379 : Fin 3 → Fin 1
s₃₆ₗ2379 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2380: 路径 (12, 11, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2380 : Fin 3 → Fin 1
s₃₆ₗ2380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2381: 路径 (12, 11, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2381 : Fin 3 → Fin 1
s₃₆ₗ2381 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2382: 路径 (12, 11, 8, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2382 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2382 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2382 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2382 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2382 fzero fzero = refl
orth₃₆ₗ2382 fzero (fsuc fzero) = refl
orth₃₆ₗ2382 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2382 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2382 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2382 = line-bound≡ B₃₆ A₃₆ₗ2382 9 refl

--   叶 2383: 路径 (12, 11, 8, 5, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2383 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2383 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2383 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2383 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2383 fzero fzero = refl
orth₃₆ₗ2383 fzero (fsuc fzero) = refl
orth₃₆ₗ2383 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2383 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2383 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2383 = line-bound≡ B₃₆ A₃₆ₗ2383 9 refl

--   叶 2384: 路径 (12, 11, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2384 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2384 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2384 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2384 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2384 fzero fzero = refl
orth₃₆ₗ2384 fzero (fsuc fzero) = refl
orth₃₆ₗ2384 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2384 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2384 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2384 = line-bound≡ B₃₆ A₃₆ₗ2384 9 refl

--   叶 2385: 路径 (12, 11, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2385 : Fin 2 → Fin 1
s₃₆ₗ2385 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2386: 路径 (12, 11, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2386 : Fin 3 → Fin 1
s₃₆ₗ2386 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2387: 路径 (12, 11, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2387 : Fin 3 → Fin 1
s₃₆ₗ2387 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2388: 路径 (12, 11, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2388 : Fin 3 → Fin 1
s₃₆ₗ2388 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2389: 路径 (12, 11, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2389 : Fin 3 → Fin 1
s₃₆ₗ2389 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2390: 路径 (12, 11, 8, 6, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2390 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2390 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2390 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2390 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2390 fzero fzero = refl
orth₃₆ₗ2390 fzero (fsuc fzero) = refl
orth₃₆ₗ2390 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2390 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2390 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2390 = line-bound≡ B₃₆ A₃₆ₗ2390 9 refl

--   叶 2391: 路径 (12, 11, 8, 6, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2391 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2391 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2391 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2391 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2391 fzero fzero = refl
orth₃₆ₗ2391 fzero (fsuc fzero) = refl
orth₃₆ₗ2391 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2391 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2391 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2391 = line-bound≡ B₃₆ A₃₆ₗ2391 9 refl

--   叶 2392: 路径 (12, 11, 8, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2392 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2392 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2392 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2392 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2392 fzero fzero = refl
orth₃₆ₗ2392 fzero (fsuc fzero) = refl
orth₃₆ₗ2392 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2392 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2392 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2392 = line-bound≡ B₃₆ A₃₆ₗ2392 9 refl

--   叶 2393: 路径 (12, 11, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2393 : Fin 3 → Fin 1
s₃₆ₗ2393 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2394: 路径 (12, 11, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2394 : Fin 3 → Fin 1
s₃₆ₗ2394 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2395: 路径 (12, 11, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2395 : Fin 3 → Fin 1
s₃₆ₗ2395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2396: 路径 (12, 11, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2396 : Fin 3 → Fin 1
s₃₆ₗ2396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2397: 路径 (12, 11, 8, 6, 5, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2397 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2397 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2397 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2397 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2397 fzero fzero = refl
orth₃₆ₗ2397 fzero (fsuc fzero) = refl
orth₃₆ₗ2397 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2397 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2397 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2397 = line-bound≡ B₃₆ A₃₆ₗ2397 9 refl

--   叶 2398: 路径 (12, 11, 8, 6, 5, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2398 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2398 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2398 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2398 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2398 fzero fzero = refl
orth₃₆ₗ2398 fzero (fsuc fzero) = refl
orth₃₆ₗ2398 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2398 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2398 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2398 = line-bound≡ B₃₆ A₃₆ₗ2398 9 refl

--   叶 2399: 路径 (12, 11, 8, 6, 5, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2399 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2399 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2399 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2399 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2399 fzero fzero = refl
orth₃₆ₗ2399 fzero (fsuc fzero) = refl
orth₃₆ₗ2399 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2399 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2399 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2399 = line-bound≡ B₃₆ A₃₆ₗ2399 9 refl

--   叶 2400: 路径 (12, 11, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2400 : Fin 2 → Fin 1
s₃₆ₗ2400 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2401: 路径 (12, 11, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2401 : Fin 2 → Fin 1
s₃₆ₗ2401 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2402: 路径 (12, 11, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2402 : Fin 3 → Fin 1
s₃₆ₗ2402 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2403: 路径 (12, 11, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2403 : Fin 3 → Fin 1
s₃₆ₗ2403 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2404: 路径 (12, 11, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2404 : Fin 3 → Fin 1
s₃₆ₗ2404 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2405: 路径 (12, 11, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2405 : Fin 3 → Fin 1
s₃₆ₗ2405 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2406: 路径 (12, 11, 8, 7, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2406 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2406 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2406 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2406 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2406 fzero fzero = refl
orth₃₆ₗ2406 fzero (fsuc fzero) = refl
orth₃₆ₗ2406 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2406 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2406 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2406 = line-bound≡ B₃₆ A₃₆ₗ2406 9 refl

--   叶 2407: 路径 (12, 11, 8, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2407 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2407 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2407 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2407 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2407 fzero fzero = refl
orth₃₆ₗ2407 fzero (fsuc fzero) = refl
orth₃₆ₗ2407 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2407 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2407 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2407 = line-bound≡ B₃₆ A₃₆ₗ2407 9 refl

--   叶 2408: 路径 (12, 11, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2408 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2408 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2408 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2408 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2408 fzero fzero = refl
orth₃₆ₗ2408 fzero (fsuc fzero) = refl
orth₃₆ₗ2408 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2408 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2408 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2408 = line-bound≡ B₃₆ A₃₆ₗ2408 9 refl

--   叶 2409: 路径 (12, 11, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2409 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2409 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2409 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2409 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2409 fzero fzero = refl
orth₃₆ₗ2409 fzero (fsuc fzero) = refl
orth₃₆ₗ2409 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2409 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2409 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2409 = line-bound≡ B₃₆ A₃₆ₗ2409 9 refl

--   叶 2410: 路径 (12, 11, 8, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2410 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2410 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2410 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2410 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2410 fzero fzero = refl
orth₃₆ₗ2410 fzero (fsuc fzero) = refl
orth₃₆ₗ2410 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2410 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2410 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2410 = line-bound≡ B₃₆ A₃₆ₗ2410 9 refl

--   叶 2411: 路径 (12, 11, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2411 : Fin 2 → Fin 1
s₃₆ₗ2411 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2412: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2412 : Fin 2 → Fin 1
s₃₆ₗ2412 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2413: 路径 (12, 11, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2413 : Fin 3 → Fin 1
s₃₆ₗ2413 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2414: 路径 (12, 11, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2414 : Fin 3 → Fin 1
s₃₆ₗ2414 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2415: 路径 (12, 11, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2415 : Fin 3 → Fin 1
s₃₆ₗ2415 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2416: 路径 (12, 11, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2416 : Fin 3 → Fin 1
s₃₆ₗ2416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2417: 路径 (12, 11, 9, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2417 : Fin 3 → Fin 1
s₃₆ₗ2417 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2418: 路径 (12, 11, 9, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2418 : Fin 3 → Fin 1
s₃₆ₗ2418 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2419: 路径 (12, 11, 9, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2419 : Fin 3 → Fin 1
s₃₆ₗ2419 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2420: 路径 (12, 11, 9, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2420 : Fin 3 → Fin 1
s₃₆ₗ2420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2421: 路径 (12, 11, 9, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2421 : Fin 2 → Fin 1
s₃₆ₗ2421 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2422: 路径 (12, 11, 9, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2422 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2422 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2422 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2422 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2422 fzero fzero = refl
orth₃₆ₗ2422 fzero (fsuc fzero) = refl
orth₃₆ₗ2422 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2422 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2422 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2422 = line-bound≡ B₃₆ A₃₆ₗ2422 9 refl

--   叶 2423: 路径 (12, 11, 9, 4), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2423 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2423 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2423 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2423 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2423 fzero fzero = refl
orth₃₆ₗ2423 fzero (fsuc fzero) = refl
orth₃₆ₗ2423 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2423 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2423 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2423 = line-bound≡ B₃₆ A₃₆ₗ2423 9 refl

--   叶 2424: 路径 (12, 11, 9, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2424 : Fin 3 → Fin 1
s₃₆ₗ2424 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2425: 路径 (12, 11, 9, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2425 : Fin 3 → Fin 1
s₃₆ₗ2425 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2426: 路径 (12, 11, 9, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2426 : Fin 3 → Fin 1
s₃₆ₗ2426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2427: 路径 (12, 11, 9, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2427 : Fin 3 → Fin 1
s₃₆ₗ2427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2428: 路径 (12, 11, 9, 5, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2428 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2428 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2428 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2428 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2428 fzero fzero = refl
orth₃₆ₗ2428 fzero (fsuc fzero) = refl
orth₃₆ₗ2428 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2428 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2428 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2428 = line-bound≡ B₃₆ A₃₆ₗ2428 9 refl

--   叶 2429: 路径 (12, 11, 9, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2429 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2429 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2429 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2429 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2429 fzero fzero = refl
orth₃₆ₗ2429 fzero (fsuc fzero) = refl
orth₃₆ₗ2429 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2429 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2429 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2429 = line-bound≡ B₃₆ A₃₆ₗ2429 9 refl

--   叶 2430: 路径 (12, 11, 9, 5, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2430 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2430 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2430 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2430 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2430 fzero fzero = refl
orth₃₆ₗ2430 fzero (fsuc fzero) = refl
orth₃₆ₗ2430 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2430 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2430 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2430 = line-bound≡ B₃₆ A₃₆ₗ2430 9 refl

--   叶 2431: 路径 (12, 11, 9, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2431 : Fin 2 → Fin 1
s₃₆ₗ2431 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2432: 路径 (12, 11, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2432 : Fin 3 → Fin 1
s₃₆ₗ2432 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2433: 路径 (12, 11, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2433 : Fin 3 → Fin 1
s₃₆ₗ2433 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2434: 路径 (12, 11, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2434 : Fin 3 → Fin 1
s₃₆ₗ2434 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2435: 路径 (12, 11, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2435 : Fin 3 → Fin 1
s₃₆ₗ2435 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2436: 路径 (12, 11, 9, 6, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2436 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2436 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2436 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2436 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2436 fzero fzero = refl
orth₃₆ₗ2436 fzero (fsuc fzero) = refl
orth₃₆ₗ2436 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2436 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2436 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2436 = line-bound≡ B₃₆ A₃₆ₗ2436 9 refl

--   叶 2437: 路径 (12, 11, 9, 6, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2437 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2437 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2437 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2437 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2437 fzero fzero = refl
orth₃₆ₗ2437 fzero (fsuc fzero) = refl
orth₃₆ₗ2437 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2437 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2437 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2437 = line-bound≡ B₃₆ A₃₆ₗ2437 9 refl

--   叶 2438: 路径 (12, 11, 9, 6, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2438 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2438 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2438 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2438 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2438 fzero fzero = refl
orth₃₆ₗ2438 fzero (fsuc fzero) = refl
orth₃₆ₗ2438 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2438 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2438 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2438 = line-bound≡ B₃₆ A₃₆ₗ2438 9 refl

--   叶 2439: 路径 (12, 11, 9, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2439 : Fin 3 → Fin 1
s₃₆ₗ2439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2440: 路径 (12, 11, 9, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2440 : Fin 3 → Fin 1
s₃₆ₗ2440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2441: 路径 (12, 11, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2441 : Fin 3 → Fin 1
s₃₆ₗ2441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2442: 路径 (12, 11, 9, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2442 : Fin 3 → Fin 1
s₃₆ₗ2442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2443: 路径 (12, 11, 9, 6, 5, 2), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2443 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2443 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2443 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2443 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2443 fzero fzero = refl
orth₃₆ₗ2443 fzero (fsuc fzero) = refl
orth₃₆ₗ2443 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2443 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2443 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2443 = line-bound≡ B₃₆ A₃₆ₗ2443 9 refl

--   叶 2444: 路径 (12, 11, 9, 6, 5, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2444 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2444 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2444 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2444 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2444 fzero fzero = refl
orth₃₆ₗ2444 fzero (fsuc fzero) = refl
orth₃₆ₗ2444 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2444 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2444 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2444 = line-bound≡ B₃₆ A₃₆ₗ2444 9 refl

--   叶 2445: 路径 (12, 11, 9, 6, 5, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2445 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2445 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2445 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2445 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2445 fzero fzero = refl
orth₃₆ₗ2445 fzero (fsuc fzero) = refl
orth₃₆ₗ2445 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2445 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2445 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2445 = line-bound≡ B₃₆ A₃₆ₗ2445 9 refl

--   叶 2446: 路径 (12, 11, 9, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2446 : Fin 2 → Fin 1
s₃₆ₗ2446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2447: 路径 (12, 11, 9, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2447 : Fin 2 → Fin 1
s₃₆ₗ2447 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2448: 路径 (12, 11, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2448 : Fin 3 → Fin 1
s₃₆ₗ2448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2449: 路径 (12, 11, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2449 : Fin 3 → Fin 1
s₃₆ₗ2449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2450: 路径 (12, 11, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2450 : Fin 3 → Fin 1
s₃₆ₗ2450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2451: 路径 (12, 11, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2451 : Fin 3 → Fin 1
s₃₆ₗ2451 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2452: 路径 (12, 11, 9, 7, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2452 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2452 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2452 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2452 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2452 fzero fzero = refl
orth₃₆ₗ2452 fzero (fsuc fzero) = refl
orth₃₆ₗ2452 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2452 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2452 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2452 = line-bound≡ B₃₆ A₃₆ₗ2452 9 refl

--   叶 2453: 路径 (12, 11, 9, 7, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2453 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2453 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2453 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2453 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2453 fzero fzero = refl
orth₃₆ₗ2453 fzero (fsuc fzero) = refl
orth₃₆ₗ2453 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2453 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2453 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2453 = line-bound≡ B₃₆ A₃₆ₗ2453 9 refl

--   叶 2454: 路径 (12, 11, 9, 7, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2454 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2454 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2454 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2454 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2454 fzero fzero = refl
orth₃₆ₗ2454 fzero (fsuc fzero) = refl
orth₃₆ₗ2454 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2454 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2454 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2454 = line-bound≡ B₃₆ A₃₆ₗ2454 9 refl

--   叶 2455: 路径 (12, 11, 9, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2455 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2455 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2455 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2455 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2455 fzero fzero = refl
orth₃₆ₗ2455 fzero (fsuc fzero) = refl
orth₃₆ₗ2455 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2455 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2455 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2455 = line-bound≡ B₃₆ A₃₆ₗ2455 9 refl

--   叶 2456: 路径 (12, 11, 9, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2456 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2456 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2456 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2456 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2456 fzero fzero = refl
orth₃₆ₗ2456 fzero (fsuc fzero) = refl
orth₃₆ₗ2456 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2456 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2456 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2456 = line-bound≡ B₃₆ A₃₆ₗ2456 9 refl

--   叶 2457: 路径 (12, 11, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2457 : Fin 2 → Fin 1
s₃₆ₗ2457 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2458: 路径 (12, 11, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2458 : Fin 3 → Fin 1
s₃₆ₗ2458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2459: 路径 (12, 11, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2459 : Fin 3 → Fin 1
s₃₆ₗ2459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2460: 路径 (12, 11, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2460 : Fin 3 → Fin 1
s₃₆ₗ2460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2461: 路径 (12, 11, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2461 : Fin 3 → Fin 1
s₃₆ₗ2461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2462: 路径 (12, 11, 9, 8, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2462 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2462 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2462 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2462 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2462 fzero fzero = refl
orth₃₆ₗ2462 fzero (fsuc fzero) = refl
orth₃₆ₗ2462 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2462 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2462 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2462 = line-bound≡ B₃₆ A₃₆ₗ2462 9 refl

--   叶 2463: 路径 (12, 11, 9, 8, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2463 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2463 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2463 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2463 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2463 fzero fzero = refl
orth₃₆ₗ2463 fzero (fsuc fzero) = refl
orth₃₆ₗ2463 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2463 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2463 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2463 = line-bound≡ B₃₆ A₃₆ₗ2463 9 refl

--   叶 2464: 路径 (12, 11, 9, 8, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2464 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2464 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2464 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2464 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2464 fzero fzero = refl
orth₃₆ₗ2464 fzero (fsuc fzero) = refl
orth₃₆ₗ2464 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2464 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2464 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2464 = line-bound≡ B₃₆ A₃₆ₗ2464 9 refl

--   叶 2465: 路径 (12, 11, 9, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2465 : Fin 3 → Fin 1
s₃₆ₗ2465 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2466: 路径 (12, 11, 9, 8, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2466 : Fin 3 → Fin 1
s₃₆ₗ2466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2467: 路径 (12, 11, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2467 : Fin 3 → Fin 1
s₃₆ₗ2467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2468: 路径 (12, 11, 9, 8, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2468 : Fin 3 → Fin 1
s₃₆ₗ2468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2469: 路径 (12, 11, 9, 8, 5, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2469 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2469 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2469 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2469 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2469 fzero fzero = refl
orth₃₆ₗ2469 fzero (fsuc fzero) = refl
orth₃₆ₗ2469 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2469 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2469 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2469 = line-bound≡ B₃₆ A₃₆ₗ2469 9 refl

--   叶 2470: 路径 (12, 11, 9, 8, 5, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2470 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2470 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2470 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2470 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2470 fzero fzero = refl
orth₃₆ₗ2470 fzero (fsuc fzero) = refl
orth₃₆ₗ2470 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2470 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2470 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2470 = line-bound≡ B₃₆ A₃₆ₗ2470 9 refl

--   叶 2471: 路径 (12, 11, 9, 8, 5, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2471 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2471 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2471 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2471 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2471 fzero fzero = refl
orth₃₆ₗ2471 fzero (fsuc fzero) = refl
orth₃₆ₗ2471 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2471 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2471 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2471 = line-bound≡ B₃₆ A₃₆ₗ2471 9 refl

--   叶 2472: 路径 (12, 11, 9, 8, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2472 : Fin 2 → Fin 1
s₃₆ₗ2472 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2473: 路径 (12, 11, 9, 8, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2473 : Fin 3 → Fin 1
s₃₆ₗ2473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2474: 路径 (12, 11, 9, 8, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2474 : Fin 3 → Fin 1
s₃₆ₗ2474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2475: 路径 (12, 11, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2475 : Fin 3 → Fin 1
s₃₆ₗ2475 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2476: 路径 (12, 11, 9, 8, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2476 : Fin 3 → Fin 1
s₃₆ₗ2476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2477: 路径 (12, 11, 9, 8, 6, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2477 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2477 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2477 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2477 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2477 fzero fzero = refl
orth₃₆ₗ2477 fzero (fsuc fzero) = refl
orth₃₆ₗ2477 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2477 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2477 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2477 = line-bound≡ B₃₆ A₃₆ₗ2477 9 refl

--   叶 2478: 路径 (12, 11, 9, 8, 6, 3), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2478 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2478 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2478 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2478 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2478 fzero fzero = refl
orth₃₆ₗ2478 fzero (fsuc fzero) = refl
orth₃₆ₗ2478 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2478 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2478 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2478 = line-bound≡ B₃₆ A₃₆ₗ2478 9 refl

--   叶 2479: 路径 (12, 11, 9, 8, 6, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2479 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2479 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2479 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2479 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2479 fzero fzero = refl
orth₃₆ₗ2479 fzero (fsuc fzero) = refl
orth₃₆ₗ2479 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2479 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2479 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2479 = line-bound≡ B₃₆ A₃₆ₗ2479 9 refl

--   叶 2480: 路径 (12, 11, 9, 8, 6, 5, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2480 : Fin 3 → Fin 1
s₃₆ₗ2480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2481: 路径 (12, 11, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2481 : Fin 3 → Fin 1
s₃₆ₗ2481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2482: 路径 (12, 11, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2482 : Fin 3 → Fin 1
s₃₆ₗ2482 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2483: 路径 (12, 11, 9, 8, 6, 5, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2483 : Fin 3 → Fin 1
s₃₆ₗ2483 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2484: 路径 (12, 11, 9, 8, 6, 5, 2), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2484 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2484 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2484 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2484 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2484 fzero fzero = refl
orth₃₆ₗ2484 fzero (fsuc fzero) = refl
orth₃₆ₗ2484 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2484 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2484 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2484 = line-bound≡ B₃₆ A₃₆ₗ2484 9 refl

--   叶 2485: 路径 (12, 11, 9, 8, 6, 5, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2485 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2485 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2485 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2485 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2485 fzero fzero = refl
orth₃₆ₗ2485 fzero (fsuc fzero) = refl
orth₃₆ₗ2485 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2485 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2485 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2485 = line-bound≡ B₃₆ A₃₆ₗ2485 9 refl

--   叶 2486: 路径 (12, 11, 9, 8, 6, 5, 4), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2486 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2486 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2486 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2486 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2486 fzero fzero = refl
orth₃₆ₗ2486 fzero (fsuc fzero) = refl
orth₃₆ₗ2486 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2486 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2486 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2486 = line-bound≡ B₃₆ A₃₆ₗ2486 9 refl

--   叶 2487: 路径 (12, 11, 9, 8, 6, 5, 5), 选格 [5, 6], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2487 : Fin 2 → Fin 1
s₃₆ₗ2487 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2488: 路径 (12, 11, 9, 8, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2488 : Fin 2 → Fin 1
s₃₆ₗ2488 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2489: 路径 (12, 11, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2489 : Fin 3 → Fin 1
s₃₆ₗ2489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2490: 路径 (12, 11, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2490 : Fin 3 → Fin 1
s₃₆ₗ2490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2491: 路径 (12, 11, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2491 : Fin 3 → Fin 1
s₃₆ₗ2491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2492: 路径 (12, 11, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2492 : Fin 3 → Fin 1
s₃₆ₗ2492 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2493: 路径 (12, 11, 9, 8, 7, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2493 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2493 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2493 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2493 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2493 fzero fzero = refl
orth₃₆ₗ2493 fzero (fsuc fzero) = refl
orth₃₆ₗ2493 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2493 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2493 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2493 = line-bound≡ B₃₆ A₃₆ₗ2493 9 refl

--   叶 2494: 路径 (12, 11, 9, 8, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2494 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2494 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2494 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2494 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2494 fzero fzero = refl
orth₃₆ₗ2494 fzero (fsuc fzero) = refl
orth₃₆ₗ2494 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2494 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2494 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2494 = line-bound≡ B₃₆ A₃₆ₗ2494 9 refl

--   叶 2495: 路径 (12, 11, 9, 8, 7, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2495 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2495 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2495 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2495 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2495 fzero fzero = refl
orth₃₆ₗ2495 fzero (fsuc fzero) = refl
orth₃₆ₗ2495 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2495 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2495 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2495 = line-bound≡ B₃₆ A₃₆ₗ2495 9 refl

--   叶 2496: 路径 (12, 11, 9, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2496 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2496 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2496 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2496 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2496 fzero fzero = refl
orth₃₆ₗ2496 fzero (fsuc fzero) = refl
orth₃₆ₗ2496 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2496 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2496 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2496 = line-bound≡ B₃₆ A₃₆ₗ2496 9 refl

--   叶 2497: 路径 (12, 11, 9, 8, 7, 6), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2497 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2497 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2497 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2497 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2497 fzero fzero = refl
orth₃₆ₗ2497 fzero (fsuc fzero) = refl
orth₃₆ₗ2497 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2497 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2497 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2497 = line-bound≡ B₃₆ A₃₆ₗ2497 9 refl

--   叶 2498: 路径 (12, 11, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2498 : Fin 2 → Fin 1
s₃₆ₗ2498 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2499: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2499 : Fin 2 → Fin 1
s₃₆ₗ2499 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2500: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2500 : Fin 2 → Fin 1
s₃₆ₗ2500 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2501: 路径 (12, 11, 10, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2501 : Fin 3 → Fin 1
s₃₆ₗ2501 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2502: 路径 (12, 11, 10, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2502 : Fin 3 → Fin 1
s₃₆ₗ2502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2503: 路径 (12, 11, 10, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2503 : Fin 3 → Fin 1
s₃₆ₗ2503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2504: 路径 (12, 11, 10, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2504 : Fin 3 → Fin 1
s₃₆ₗ2504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2505: 路径 (12, 11, 10, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2505 : Fin 3 → Fin 1
s₃₆ₗ2505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2506: 路径 (12, 11, 10, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2506 : Fin 3 → Fin 1
s₃₆ₗ2506 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2507: 路径 (12, 11, 10, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2507 : Fin 3 → Fin 1
s₃₆ₗ2507 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2508: 路径 (12, 11, 10, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2508 : Fin 3 → Fin 1
s₃₆ₗ2508 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2509: 路径 (12, 11, 10, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2509 : Fin 2 → Fin 1
s₃₆ₗ2509 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2510: 路径 (12, 11, 10, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2510 : Fin 3 → Fin 1
s₃₆ₗ2510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2511: 路径 (12, 11, 10, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2511 : Fin 3 → Fin 1
s₃₆ₗ2511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2512: 路径 (12, 11, 10, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2512 : Fin 3 → Fin 1
s₃₆ₗ2512 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2513: 路径 (12, 11, 10, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2513 : Fin 3 → Fin 1
s₃₆ₗ2513 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2514: 路径 (12, 11, 10, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2514 : Fin 3 → Fin 1
s₃₆ₗ2514 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2515: 路径 (12, 11, 10, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2515 : Fin 3 → Fin 1
s₃₆ₗ2515 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2516: 路径 (12, 11, 10, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2516 : Fin 3 → Fin 1
s₃₆ₗ2516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2517: 路径 (12, 11, 10, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2517 : Fin 3 → Fin 1
s₃₆ₗ2517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2518: 路径 (12, 11, 10, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2518 : Fin 2 → Fin 1
s₃₆ₗ2518 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2519: 路径 (12, 11, 10, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2519 : Fin 2 → Fin 1
s₃₆ₗ2519 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2520: 路径 (12, 11, 10, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2520 : Fin 3 → Fin 1
s₃₆ₗ2520 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2521: 路径 (12, 11, 10, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2521 : Fin 3 → Fin 1
s₃₆ₗ2521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2522: 路径 (12, 11, 10, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2522 : Fin 3 → Fin 1
s₃₆ₗ2522 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2523: 路径 (12, 11, 10, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2523 : Fin 3 → Fin 1
s₃₆ₗ2523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2524: 路径 (12, 11, 10, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2524 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2524 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2524 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2524 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2524 fzero fzero = refl
orth₃₆ₗ2524 fzero (fsuc fzero) = refl
orth₃₆ₗ2524 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2524 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2524 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2524 = line-bound≡ B₃₆ A₃₆ₗ2524 9 refl

--   叶 2525: 路径 (12, 11, 10, 4, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2525 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2525 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2525 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2525 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2525 fzero fzero = refl
orth₃₆ₗ2525 fzero (fsuc fzero) = refl
orth₃₆ₗ2525 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2525 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2525 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2525 = line-bound≡ B₃₆ A₃₆ₗ2525 9 refl

--   叶 2526: 路径 (12, 11, 10, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2526 : Fin 2 → Fin 1
s₃₆ₗ2526 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2527: 路径 (12, 11, 10, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2527 : Fin 3 → Fin 1
s₃₆ₗ2527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2528: 路径 (12, 11, 10, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2528 : Fin 3 → Fin 1
s₃₆ₗ2528 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2529: 路径 (12, 11, 10, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2529 : Fin 3 → Fin 1
s₃₆ₗ2529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2530: 路径 (12, 11, 10, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2530 : Fin 3 → Fin 1
s₃₆ₗ2530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2531: 路径 (12, 11, 10, 5, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2531 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2531 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2531 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2531 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2531 fzero fzero = refl
orth₃₆ₗ2531 fzero (fsuc fzero) = refl
orth₃₆ₗ2531 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2531 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2531 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2531 = line-bound≡ B₃₆ A₃₆ₗ2531 9 refl

--   叶 2532: 路径 (12, 11, 10, 5, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2532 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2532 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2532 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2532 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2532 fzero fzero = refl
orth₃₆ₗ2532 fzero (fsuc fzero) = refl
orth₃₆ₗ2532 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2532 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2532 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2532 = line-bound≡ B₃₆ A₃₆ₗ2532 9 refl

--   叶 2533: 路径 (12, 11, 10, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2533 : Fin 3 → Fin 1
s₃₆ₗ2533 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2534: 路径 (12, 11, 10, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2534 : Fin 3 → Fin 1
s₃₆ₗ2534 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2535: 路径 (12, 11, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2535 : Fin 3 → Fin 1
s₃₆ₗ2535 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2536: 路径 (12, 11, 10, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2536 : Fin 3 → Fin 1
s₃₆ₗ2536 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2537: 路径 (12, 11, 10, 5, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2537 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2537 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2537 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2537 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2537 fzero fzero = refl
orth₃₆ₗ2537 fzero (fsuc fzero) = refl
orth₃₆ₗ2537 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2537 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2537 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2537 = line-bound≡ B₃₆ A₃₆ₗ2537 9 refl

--   叶 2538: 路径 (12, 11, 10, 5, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2538 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2538 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2538 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2538 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2538 fzero fzero = refl
orth₃₆ₗ2538 fzero (fsuc fzero) = refl
orth₃₆ₗ2538 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2538 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2538 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2538 = line-bound≡ B₃₆ A₃₆ₗ2538 9 refl

--   叶 2539: 路径 (12, 11, 10, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2539 : Fin 2 → Fin 1
s₃₆ₗ2539 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2540: 路径 (12, 11, 10, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2540 : Fin 2 → Fin 1
s₃₆ₗ2540 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2541: 路径 (12, 11, 10, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2541 : Fin 3 → Fin 1
s₃₆ₗ2541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2542: 路径 (12, 11, 10, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2542 : Fin 3 → Fin 1
s₃₆ₗ2542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2543: 路径 (12, 11, 10, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2543 : Fin 3 → Fin 1
s₃₆ₗ2543 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2544: 路径 (12, 11, 10, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2544 : Fin 3 → Fin 1
s₃₆ₗ2544 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2545: 路径 (12, 11, 10, 6, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2545 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2545 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2545 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2545 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2545 fzero fzero = refl
orth₃₆ₗ2545 fzero (fsuc fzero) = refl
orth₃₆ₗ2545 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2545 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2545 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2545 = line-bound≡ B₃₆ A₃₆ₗ2545 9 refl

--   叶 2546: 路径 (12, 11, 10, 6, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2546 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2546 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2546 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2546 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2546 fzero fzero = refl
orth₃₆ₗ2546 fzero (fsuc fzero) = refl
orth₃₆ₗ2546 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2546 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2546 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2546 = line-bound≡ B₃₆ A₃₆ₗ2546 9 refl

--   叶 2547: 路径 (12, 11, 10, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2547 : Fin 3 → Fin 1
s₃₆ₗ2547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2548: 路径 (12, 11, 10, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2548 : Fin 3 → Fin 1
s₃₆ₗ2548 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2549: 路径 (12, 11, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2549 : Fin 3 → Fin 1
s₃₆ₗ2549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2550: 路径 (12, 11, 10, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2550 : Fin 3 → Fin 1
s₃₆ₗ2550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2551: 路径 (12, 11, 10, 6, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2551 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2551 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2551 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2551 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2551 fzero fzero = refl
orth₃₆ₗ2551 fzero (fsuc fzero) = refl
orth₃₆ₗ2551 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2551 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2551 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2551 = line-bound≡ B₃₆ A₃₆ₗ2551 9 refl

--   叶 2552: 路径 (12, 11, 10, 6, 4, 3), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2552 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2552 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2552 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2552 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2552 fzero fzero = refl
orth₃₆ₗ2552 fzero (fsuc fzero) = refl
orth₃₆ₗ2552 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2552 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2552 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2552 = line-bound≡ B₃₆ A₃₆ₗ2552 9 refl

--   叶 2553: 路径 (12, 11, 10, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2553 : Fin 2 → Fin 1
s₃₆ₗ2553 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2554: 路径 (12, 11, 10, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2554 : Fin 3 → Fin 1
s₃₆ₗ2554 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2555: 路径 (12, 11, 10, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2555 : Fin 3 → Fin 1
s₃₆ₗ2555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2556: 路径 (12, 11, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2556 : Fin 3 → Fin 1
s₃₆ₗ2556 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2557: 路径 (12, 11, 10, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2557 : Fin 3 → Fin 1
s₃₆ₗ2557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2558: 路径 (12, 11, 10, 6, 5, 2), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2558 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2558 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2558 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2558 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2558 fzero fzero = refl
orth₃₆ₗ2558 fzero (fsuc fzero) = refl
orth₃₆ₗ2558 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2558 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2558 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2558 = line-bound≡ B₃₆ A₃₆ₗ2558 9 refl

--   叶 2559: 路径 (12, 11, 10, 6, 5, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2559 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2559 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2559 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2559 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2559 fzero fzero = refl
orth₃₆ₗ2559 fzero (fsuc fzero) = refl
orth₃₆ₗ2559 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2559 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2559 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2559 = line-bound≡ B₃₆ A₃₆ₗ2559 9 refl

--   叶 2560: 路径 (12, 11, 10, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2560 : Fin 3 → Fin 1
s₃₆ₗ2560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2561: 路径 (12, 11, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2561 : Fin 3 → Fin 1
s₃₆ₗ2561 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2562: 路径 (12, 11, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2562 : Fin 3 → Fin 1
s₃₆ₗ2562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2563: 路径 (12, 11, 10, 6, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2563 : Fin 3 → Fin 1
s₃₆ₗ2563 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2564: 路径 (12, 11, 10, 6, 5, 4, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2564 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2564 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2564 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2564 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2564 fzero fzero = refl
orth₃₆ₗ2564 fzero (fsuc fzero) = refl
orth₃₆ₗ2564 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2564 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2564 = line-bound≡ B₃₆ A₃₆ₗ2564 9 refl

--   叶 2565: 路径 (12, 11, 10, 6, 5, 4, 3), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2565 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2565 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2565 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2565 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2565 fzero fzero = refl
orth₃₆ₗ2565 fzero (fsuc fzero) = refl
orth₃₆ₗ2565 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2565 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2565 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2565 = line-bound≡ B₃₆ A₃₆ₗ2565 9 refl

--   叶 2566: 路径 (12, 11, 10, 6, 5, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2566 : Fin 2 → Fin 1
s₃₆ₗ2566 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2567: 路径 (12, 11, 10, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2567 : Fin 2 → Fin 1
s₃₆ₗ2567 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2568: 路径 (12, 11, 10, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2568 : Fin 2 → Fin 1
s₃₆ₗ2568 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2569: 路径 (12, 11, 10, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2569 : Fin 3 → Fin 1
s₃₆ₗ2569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2570: 路径 (12, 11, 10, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2570 : Fin 3 → Fin 1
s₃₆ₗ2570 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2571: 路径 (12, 11, 10, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2571 : Fin 3 → Fin 1
s₃₆ₗ2571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2572: 路径 (12, 11, 10, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2572 : Fin 3 → Fin 1
s₃₆ₗ2572 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2573: 路径 (12, 11, 10, 7, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2573 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2573 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2573 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2573 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2573 fzero fzero = refl
orth₃₆ₗ2573 fzero (fsuc fzero) = refl
orth₃₆ₗ2573 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2573 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2573 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2573 = line-bound≡ B₃₆ A₃₆ₗ2573 9 refl

--   叶 2574: 路径 (12, 11, 10, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2574 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2574 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2574 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2574 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2574 fzero fzero = refl
orth₃₆ₗ2574 fzero (fsuc fzero) = refl
orth₃₆ₗ2574 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2574 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2574 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2574 = line-bound≡ B₃₆ A₃₆ₗ2574 9 refl

--   叶 2575: 路径 (12, 11, 10, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2575 : Fin 3 → Fin 1
s₃₆ₗ2575 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2576: 路径 (12, 11, 10, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2576 : Fin 3 → Fin 1
s₃₆ₗ2576 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2577: 路径 (12, 11, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2577 : Fin 3 → Fin 1
s₃₆ₗ2577 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2578: 路径 (12, 11, 10, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2578 : Fin 3 → Fin 1
s₃₆ₗ2578 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2579: 路径 (12, 11, 10, 7, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2579 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2579 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2579 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2579 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2579 fzero fzero = refl
orth₃₆ₗ2579 fzero (fsuc fzero) = refl
orth₃₆ₗ2579 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2579 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2579 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2579 = line-bound≡ B₃₆ A₃₆ₗ2579 9 refl

--   叶 2580: 路径 (12, 11, 10, 7, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2580 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2580 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2580 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2580 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2580 fzero fzero = refl
orth₃₆ₗ2580 fzero (fsuc fzero) = refl
orth₃₆ₗ2580 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2580 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2580 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2580 = line-bound≡ B₃₆ A₃₆ₗ2580 9 refl

--   叶 2581: 路径 (12, 11, 10, 7, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2581 : Fin 2 → Fin 1
s₃₆ₗ2581 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2582: 路径 (12, 11, 10, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2582 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2582 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2582 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2582 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2582 fzero fzero = refl
orth₃₆ₗ2582 fzero (fsuc fzero) = refl
orth₃₆ₗ2582 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2582 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2582 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2582 = line-bound≡ B₃₆ A₃₆ₗ2582 9 refl

--   叶 2583: 路径 (12, 11, 10, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2583 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2583 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2583 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2583 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2583 fzero fzero = refl
orth₃₆ₗ2583 fzero (fsuc fzero) = refl
orth₃₆ₗ2583 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2583 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2583 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2583 = line-bound≡ B₃₆ A₃₆ₗ2583 9 refl

--   叶 2584: 路径 (12, 11, 10, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2584 : Fin 2 → Fin 1
s₃₆ₗ2584 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2585: 路径 (12, 11, 10, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2585 : Fin 3 → Fin 1
s₃₆ₗ2585 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2586: 路径 (12, 11, 10, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2586 : Fin 3 → Fin 1
s₃₆ₗ2586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2587: 路径 (12, 11, 10, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2587 : Fin 3 → Fin 1
s₃₆ₗ2587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2588: 路径 (12, 11, 10, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2588 : Fin 3 → Fin 1
s₃₆ₗ2588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2589: 路径 (12, 11, 10, 8, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2589 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2589 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2589 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2589 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2589 fzero fzero = refl
orth₃₆ₗ2589 fzero (fsuc fzero) = refl
orth₃₆ₗ2589 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2589 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2589 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2589 = line-bound≡ B₃₆ A₃₆ₗ2589 9 refl

--   叶 2590: 路径 (12, 11, 10, 8, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2590 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2590 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2590 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2590 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2590 fzero fzero = refl
orth₃₆ₗ2590 fzero (fsuc fzero) = refl
orth₃₆ₗ2590 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2590 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2590 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2590 = line-bound≡ B₃₆ A₃₆ₗ2590 9 refl

--   叶 2591: 路径 (12, 11, 10, 8, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2591 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2591 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2591 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2591 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2591 fzero fzero = refl
orth₃₆ₗ2591 fzero (fsuc fzero) = refl
orth₃₆ₗ2591 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2591 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2591 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2591 = line-bound≡ B₃₆ A₃₆ₗ2591 9 refl

--   叶 2592: 路径 (12, 11, 10, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2592 : Fin 3 → Fin 1
s₃₆ₗ2592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2593: 路径 (12, 11, 10, 8, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2593 : Fin 3 → Fin 1
s₃₆ₗ2593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2594: 路径 (12, 11, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2594 : Fin 3 → Fin 1
s₃₆ₗ2594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2595: 路径 (12, 11, 10, 8, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2595 : Fin 3 → Fin 1
s₃₆ₗ2595 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2596: 路径 (12, 11, 10, 8, 5, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2596 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2596 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2596 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2596 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2596 fzero fzero = refl
orth₃₆ₗ2596 fzero (fsuc fzero) = refl
orth₃₆ₗ2596 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2596 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2596 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2596 = line-bound≡ B₃₆ A₃₆ₗ2596 9 refl

--   叶 2597: 路径 (12, 11, 10, 8, 5, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2597 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2597 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2597 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2597 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2597 fzero fzero = refl
orth₃₆ₗ2597 fzero (fsuc fzero) = refl
orth₃₆ₗ2597 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2597 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2597 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2597 = line-bound≡ B₃₆ A₃₆ₗ2597 9 refl

--   叶 2598: 路径 (12, 11, 10, 8, 5, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2598 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2598 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2598 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2598 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2598 fzero fzero = refl
orth₃₆ₗ2598 fzero (fsuc fzero) = refl
orth₃₆ₗ2598 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2598 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2598 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2598 = line-bound≡ B₃₆ A₃₆ₗ2598 9 refl

--   叶 2599: 路径 (12, 11, 10, 8, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2599 : Fin 2 → Fin 1
s₃₆ₗ2599 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2600: 路径 (12, 11, 10, 8, 6), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2600 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2600 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2600 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2600 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2600 fzero fzero = refl
orth₃₆ₗ2600 fzero (fsuc fzero) = refl
orth₃₆ₗ2600 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2600 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2600 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2600 = line-bound≡ B₃₆ A₃₆ₗ2600 9 refl

--   叶 2601: 路径 (12, 11, 10, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2601 : Fin 3 → Fin 1
s₃₆ₗ2601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2602: 路径 (12, 11, 10, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2602 : Fin 3 → Fin 1
s₃₆ₗ2602 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2603: 路径 (12, 11, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2603 : Fin 3 → Fin 1
s₃₆ₗ2603 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2604: 路径 (12, 11, 10, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2604 : Fin 3 → Fin 1
s₃₆ₗ2604 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2605: 路径 (12, 11, 10, 8, 7, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2605 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2605 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2605 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2605 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2605 fzero fzero = refl
orth₃₆ₗ2605 fzero (fsuc fzero) = refl
orth₃₆ₗ2605 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2605 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2605 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2605 = line-bound≡ B₃₆ A₃₆ₗ2605 9 refl

--   叶 2606: 路径 (12, 11, 10, 8, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2606 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2606 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2606 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2606 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2606 fzero fzero = refl
orth₃₆ₗ2606 fzero (fsuc fzero) = refl
orth₃₆ₗ2606 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2606 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2606 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2606 = line-bound≡ B₃₆ A₃₆ₗ2606 9 refl

--   叶 2607: 路径 (12, 11, 10, 8, 7, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2607 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2607 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2607 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2607 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2607 fzero fzero = refl
orth₃₆ₗ2607 fzero (fsuc fzero) = refl
orth₃₆ₗ2607 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2607 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2607 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2607 = line-bound≡ B₃₆ A₃₆ₗ2607 9 refl

--   叶 2608: 路径 (12, 11, 10, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2608 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2608 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2608 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2608 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2608 fzero fzero = refl
orth₃₆ₗ2608 fzero (fsuc fzero) = refl
orth₃₆ₗ2608 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2608 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2608 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2608 = line-bound≡ B₃₆ A₃₆ₗ2608 9 refl

--   叶 2609: 路径 (12, 11, 10, 8, 7, 6), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2609 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2609 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2609 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2609 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2609 fzero fzero = refl
orth₃₆ₗ2609 fzero (fsuc fzero) = refl
orth₃₆ₗ2609 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2609 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2609 = line-bound≡ B₃₆ A₃₆ₗ2609 9 refl

--   叶 2610: 路径 (12, 11, 10, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2610 : Fin 2 → Fin 1
s₃₆ₗ2610 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2611: 路径 (12, 11, 10, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2611 : Fin 2 → Fin 1
s₃₆ₗ2611 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2612: 路径 (12, 11, 10, 9, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2612 : Fin 3 → Fin 1
s₃₆ₗ2612 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2613: 路径 (12, 11, 10, 9, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2613 : Fin 3 → Fin 1
s₃₆ₗ2613 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2614: 路径 (12, 11, 10, 9, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2614 : Fin 3 → Fin 1
s₃₆ₗ2614 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2615: 路径 (12, 11, 10, 9, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2615 : Fin 3 → Fin 1
s₃₆ₗ2615 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2616: 路径 (12, 11, 10, 9, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2616 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2616 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2616 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2616 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2616 fzero fzero = refl
orth₃₆ₗ2616 fzero (fsuc fzero) = refl
orth₃₆ₗ2616 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2616 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2616 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2616 = line-bound≡ B₃₆ A₃₆ₗ2616 9 refl

--   叶 2617: 路径 (12, 11, 10, 9, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2617 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2617 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2617 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2617 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2617 fzero fzero = refl
orth₃₆ₗ2617 fzero (fsuc fzero) = refl
orth₃₆ₗ2617 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2617 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2617 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2617 = line-bound≡ B₃₆ A₃₆ₗ2617 9 refl

--   叶 2618: 路径 (12, 11, 10, 9, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2618 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2618 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2618 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2618 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2618 fzero fzero = refl
orth₃₆ₗ2618 fzero (fsuc fzero) = refl
orth₃₆ₗ2618 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2618 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2618 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2618 = line-bound≡ B₃₆ A₃₆ₗ2618 9 refl

--   叶 2619: 路径 (12, 11, 10, 9, 5), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2619 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2619 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2619 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2619 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2619 fzero fzero = refl
orth₃₆ₗ2619 fzero (fsuc fzero) = refl
orth₃₆ₗ2619 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2619 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2619 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2619 = line-bound≡ B₃₆ A₃₆ₗ2619 9 refl

--   叶 2620: 路径 (12, 11, 10, 9, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2620 : Fin 3 → Fin 1
s₃₆ₗ2620 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2621: 路径 (12, 11, 10, 9, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2621 : Fin 3 → Fin 1
s₃₆ₗ2621 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2622: 路径 (12, 11, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2622 : Fin 3 → Fin 1
s₃₆ₗ2622 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2623: 路径 (12, 11, 10, 9, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2623 : Fin 3 → Fin 1
s₃₆ₗ2623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2624: 路径 (12, 11, 10, 9, 6, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2624 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2624 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2624 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2624 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2624 fzero fzero = refl
orth₃₆ₗ2624 fzero (fsuc fzero) = refl
orth₃₆ₗ2624 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2624 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2624 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2624 = line-bound≡ B₃₆ A₃₆ₗ2624 9 refl

--   叶 2625: 路径 (12, 11, 10, 9, 6, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2625 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2625 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2625 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2625 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2625 fzero fzero = refl
orth₃₆ₗ2625 fzero (fsuc fzero) = refl
orth₃₆ₗ2625 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2625 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2625 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2625 = line-bound≡ B₃₆ A₃₆ₗ2625 9 refl

--   叶 2626: 路径 (12, 11, 10, 9, 6, 4), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2626 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2626 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2626 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2626 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2626 fzero fzero = refl
orth₃₆ₗ2626 fzero (fsuc fzero) = refl
orth₃₆ₗ2626 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2626 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2626 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2626 = line-bound≡ B₃₆ A₃₆ₗ2626 9 refl

--   叶 2627: 路径 (12, 11, 10, 9, 6, 5), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2627 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2627 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2627 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2627 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2627 fzero fzero = refl
orth₃₆ₗ2627 fzero (fsuc fzero) = refl
orth₃₆ₗ2627 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2627 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2627 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2627 = line-bound≡ B₃₆ A₃₆ₗ2627 9 refl

--   叶 2628: 路径 (12, 11, 10, 9, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2628 : Fin 2 → Fin 1
s₃₆ₗ2628 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2629: 路径 (12, 11, 10, 9, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2629 : Fin 3 → Fin 1
s₃₆ₗ2629 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2630: 路径 (12, 11, 10, 9, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2630 : Fin 3 → Fin 1
s₃₆ₗ2630 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2631: 路径 (12, 11, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2631 : Fin 3 → Fin 1
s₃₆ₗ2631 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2632: 路径 (12, 11, 10, 9, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2632 : Fin 3 → Fin 1
s₃₆ₗ2632 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2633: 路径 (12, 11, 10, 9, 7, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2633 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2633 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2633 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2633 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2633 fzero fzero = refl
orth₃₆ₗ2633 fzero (fsuc fzero) = refl
orth₃₆ₗ2633 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2633 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2633 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2633 = line-bound≡ B₃₆ A₃₆ₗ2633 9 refl

--   叶 2634: 路径 (12, 11, 10, 9, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2634 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2634 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2634 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2634 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2634 fzero fzero = refl
orth₃₆ₗ2634 fzero (fsuc fzero) = refl
orth₃₆ₗ2634 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2634 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2634 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2634 = line-bound≡ B₃₆ A₃₆ₗ2634 9 refl

--   叶 2635: 路径 (12, 11, 10, 9, 7, 4), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2635 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2635 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2635 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2635 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2635 fzero fzero = refl
orth₃₆ₗ2635 fzero (fsuc fzero) = refl
orth₃₆ₗ2635 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2635 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2635 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2635 = line-bound≡ B₃₆ A₃₆ₗ2635 9 refl

--   叶 2636: 路径 (12, 11, 10, 9, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2636 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2636 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2636 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2636 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2636 fzero fzero = refl
orth₃₆ₗ2636 fzero (fsuc fzero) = refl
orth₃₆ₗ2636 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2636 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2636 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2636 = line-bound≡ B₃₆ A₃₆ₗ2636 9 refl

--   叶 2637: 路径 (12, 11, 10, 9, 7, 6), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2637 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2637 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2637 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2637 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2637 fzero fzero = refl
orth₃₆ₗ2637 fzero (fsuc fzero) = refl
orth₃₆ₗ2637 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2637 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2637 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2637 = line-bound≡ B₃₆ A₃₆ₗ2637 9 refl

--   叶 2638: 路径 (12, 11, 10, 9, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2638 : Fin 2 → Fin 1
s₃₆ₗ2638 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2639: 路径 (12, 11, 10, 9, 8, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2639 : Fin 3 → Fin 1
s₃₆ₗ2639 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2640: 路径 (12, 11, 10, 9, 8, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2640 : Fin 3 → Fin 1
s₃₆ₗ2640 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2641: 路径 (12, 11, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2641 : Fin 3 → Fin 1
s₃₆ₗ2641 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2642: 路径 (12, 11, 10, 9, 8, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2642 : Fin 3 → Fin 1
s₃₆ₗ2642 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2643: 路径 (12, 11, 10, 9, 8, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2643 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2643 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2643 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2643 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2643 fzero fzero = refl
orth₃₆ₗ2643 fzero (fsuc fzero) = refl
orth₃₆ₗ2643 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2643 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2643 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2643 = line-bound≡ B₃₆ A₃₆ₗ2643 9 refl

--   叶 2644: 路径 (12, 11, 10, 9, 8, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2644 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2644 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2644 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2644 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2644 fzero fzero = refl
orth₃₆ₗ2644 fzero (fsuc fzero) = refl
orth₃₆ₗ2644 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2644 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2644 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2644 = line-bound≡ B₃₆ A₃₆ₗ2644 9 refl

--   叶 2645: 路径 (12, 11, 10, 9, 8, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2645 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2645 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ2645 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2645 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2645 fzero fzero = refl
orth₃₆ₗ2645 fzero (fsuc fzero) = refl
orth₃₆ₗ2645 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2645 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2645 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2645 = line-bound≡ B₃₆ A₃₆ₗ2645 9 refl

--   叶 2646: 路径 (12, 11, 10, 9, 8, 5), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2646 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2646 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2646 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2646 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ2646 fzero fzero = refl
orth₃₆ₗ2646 fzero (fsuc fzero) = refl
orth₃₆ₗ2646 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2646 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2646 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2646 = line-bound≡ B₃₆ A₃₆ₗ2646 9 refl

--   叶 2647: 路径 (12, 11, 10, 9, 8, 6), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2647 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2647 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ2647 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2647 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2647 fzero fzero = refl
orth₃₆ₗ2647 fzero (fsuc fzero) = refl
orth₃₆ₗ2647 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2647 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2647 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2647 = line-bound≡ B₃₆ A₃₆ₗ2647 9 refl

--   叶 2648: 路径 (12, 11, 10, 9, 8, 7, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2648 : Fin 3 → Fin 1
s₃₆ₗ2648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2649: 路径 (12, 11, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2649 : Fin 3 → Fin 1
s₃₆ₗ2649 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2650: 路径 (12, 11, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2650 : Fin 3 → Fin 1
s₃₆ₗ2650 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2651: 路径 (12, 11, 10, 9, 8, 7, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2651 : Fin 3 → Fin 1
s₃₆ₗ2651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2652: 路径 (12, 11, 10, 9, 8, 7, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2652 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2652 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ2652 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2652 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2652 fzero fzero = refl
orth₃₆ₗ2652 fzero (fsuc fzero) = refl
orth₃₆ₗ2652 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2652 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2652 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2652 = line-bound≡ B₃₆ A₃₆ₗ2652 9 refl

--   叶 2653: 路径 (12, 11, 10, 9, 8, 7, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2653 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2653 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2653 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2653 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2653 fzero fzero = refl
orth₃₆ₗ2653 fzero (fsuc fzero) = refl
orth₃₆ₗ2653 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2653 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2653 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2653 = line-bound≡ B₃₆ A₃₆ₗ2653 9 refl

--   叶 2654: 路径 (12, 11, 10, 9, 8, 7, 4), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2654 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2654 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ2654 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2654 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ2654 fzero fzero = refl
orth₃₆ₗ2654 fzero (fsuc fzero) = refl
orth₃₆ₗ2654 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2654 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2654 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2654 = line-bound≡ B₃₆ A₃₆ₗ2654 9 refl

--   叶 2655: 路径 (12, 11, 10, 9, 8, 7, 5), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2655 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2655 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ2655 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2655 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2655 fzero fzero = refl
orth₃₆ₗ2655 fzero (fsuc fzero) = refl
orth₃₆ₗ2655 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2655 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2655 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2655 = line-bound≡ B₃₆ A₃₆ₗ2655 9 refl

--   叶 2656: 路径 (12, 11, 10, 9, 8, 7, 6), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ2656 : Fin 1 → Fin 3 → Trit
A₃₆ₗ2656 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ2656 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ2656 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2656 fzero fzero = refl
orth₃₆ₗ2656 fzero (fsuc fzero) = refl
orth₃₆ₗ2656 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ2656 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ2656 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ2656 = line-bound≡ B₃₆ A₃₆ₗ2656 9 refl

--   叶 2657: 路径 (12, 11, 10, 9, 8, 7, 7), 选格 [5, 6], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2657 : Fin 2 → Fin 1
s₃₆ₗ2657 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2658: 路径 (12, 11, 10, 9, 8, 8), 选格 [4, 5], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2658 : Fin 2 → Fin 1
s₃₆ₗ2658 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2659: 路径 (12, 11, 10, 9, 9), 选格 [3, 4], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ2659 : Fin 2 → Fin 1
s₃₆ₗ2659 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2660: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₆ₗ2660 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₆ₚ10 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2660 fzero fzero = refl
orth₃₆ₗ2660 fzero (fsuc fzero) = refl
orth₃₆ₗ2660 (fsuc fzero) fzero = refl
orth₃₆ₗ2660 (fsuc fzero) (fsuc fzero) = refl

--   叶 2661: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₃₆ₗ2661 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₆ₚ11 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2661 fzero fzero = refl
orth₃₆ₗ2661 fzero (fsuc fzero) = refl
orth₃₆ₗ2661 (fsuc fzero) fzero = refl
orth₃₆ₗ2661 (fsuc fzero) (fsuc fzero) = refl

--   叶 2662: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 14（backtracking, 10）
orth₃₆ₗ2662 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₆ₚ12 c k) ⊗ (ω₃₆ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ2662 fzero fzero = refl
orth₃₆ₗ2662 fzero (fsuc fzero) = refl
orth₃₆ₗ2662 (fsuc fzero) fzero = refl
orth₃₆ₗ2662 (fsuc fzero) (fsuc fzero) = refl

sub₃₆k₂t₀ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))
sub₃₆k₂t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₃₆ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₆ₗ2662 10 hyp₃₆ₚ12 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₃₆ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₆ₗ2661 10 hyp₃₆ₚ11 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 2 2 A₃₆ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₆ₗ2660 10 hyp₃₆ₚ10 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2659 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2658 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2657 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₃₆ₗ2656 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2656 9 hyp₃₆ₗ2656 ≤-refl
                    , leaf 1 3 A₃₆ₗ2655 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2655 9 hyp₃₆ₗ2655 ≤-refl
                    , leaf 1 3 A₃₆ₗ2654 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2654 9 hyp₃₆ₗ2654 ≤-refl
                    , leaf 1 3 A₃₆ₗ2653 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2653 9 hyp₃₆ₗ2653 ≤-refl
                    , leaf 1 3 A₃₆ₗ2652 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2652 9 hyp₃₆ₗ2652 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2650 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2649 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₆ₗ2647 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2647 9 hyp₃₆ₗ2647 ≤-refl
                 , leaf 1 3 A₃₆ₗ2646 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2646 9 hyp₃₆ₗ2646 ≤-refl
                 , leaf 1 3 A₃₆ₗ2645 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2645 9 hyp₃₆ₗ2645 ≤-refl
                 , leaf 1 3 A₃₆ₗ2644 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2644 9 hyp₃₆ₗ2644 ≤-refl
                 , leaf 1 3 A₃₆ₗ2643 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2643 9 hyp₃₆ₗ2643 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2642 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2641 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2640 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2639 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2638 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2637 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2637 9 hyp₃₆ₗ2637 ≤-refl
                 , leaf 1 3 A₃₆ₗ2636 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2636 9 hyp₃₆ₗ2636 ≤-refl
                 , leaf 1 3 A₃₆ₗ2635 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2635 9 hyp₃₆ₗ2635 ≤-refl
                 , leaf 1 3 A₃₆ₗ2634 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2634 9 hyp₃₆ₗ2634 ≤-refl
                 , leaf 1 3 A₃₆ₗ2633 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2633 9 hyp₃₆ₗ2633 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2632 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2631 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2630 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2629 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2628 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2627 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2627 9 hyp₃₆ₗ2627 ≤-refl
                 , leaf 1 3 A₃₆ₗ2626 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2626 9 hyp₃₆ₗ2626 ≤-refl
                 , leaf 1 3 A₃₆ₗ2625 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2625 9 hyp₃₆ₗ2625 ≤-refl
                 , leaf 1 3 A₃₆ₗ2624 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2624 9 hyp₃₆ₗ2624 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2622 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2621 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2620 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2619 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2619 9 hyp₃₆ₗ2619 ≤-refl
              , leaf 1 3 A₃₆ₗ2618 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2618 9 hyp₃₆ₗ2618 ≤-refl
              , leaf 1 3 A₃₆ₗ2617 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2617 9 hyp₃₆ₗ2617 ≤-refl
              , leaf 1 3 A₃₆ₗ2616 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2616 9 hyp₃₆ₗ2616 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2615 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2614 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2613 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2612 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2611 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2610 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2609 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2609 9 hyp₃₆ₗ2609 ≤-refl
                 , leaf 1 3 A₃₆ₗ2608 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2608 9 hyp₃₆ₗ2608 ≤-refl
                 , leaf 1 3 A₃₆ₗ2607 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2607 9 hyp₃₆ₗ2607 ≤-refl
                 , leaf 1 3 A₃₆ₗ2606 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2606 9 hyp₃₆ₗ2606 ≤-refl
                 , leaf 1 3 A₃₆ₗ2605 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2605 9 hyp₃₆ₗ2605 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2604 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2603 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2602 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2600 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2600 9 hyp₃₆ₗ2600 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2599 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2598 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2598 9 hyp₃₆ₗ2598 ≤-refl
                 , leaf 1 3 A₃₆ₗ2597 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2597 9 hyp₃₆ₗ2597 ≤-refl
                 , leaf 1 3 A₃₆ₗ2596 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2596 9 hyp₃₆ₗ2596 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2595 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2591 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2591 9 hyp₃₆ₗ2591 ≤-refl
              , leaf 1 3 A₃₆ₗ2590 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2590 9 hyp₃₆ₗ2590 ≤-refl
              , leaf 1 3 A₃₆ₗ2589 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2589 9 hyp₃₆ₗ2589 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2585 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2584 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2583 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2583 9 hyp₃₆ₗ2583 ≤-refl
              , leaf 1 3 A₃₆ₗ2582 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2582 9 hyp₃₆ₗ2582 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2581 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2580 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2580 9 hyp₃₆ₗ2580 ≤-refl
                 , leaf 1 3 A₃₆ₗ2579 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2579 9 hyp₃₆ₗ2579 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2578 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2577 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2576 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2575 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2574 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2574 9 hyp₃₆ₗ2574 ≤-refl
              , leaf 1 3 A₃₆ₗ2573 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2573 9 hyp₃₆ₗ2573 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2572 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2570 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2568 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2567 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2566 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₃₆ₗ2565 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2565 9 hyp₃₆ₗ2565 ≤-refl
                    , leaf 1 3 A₃₆ₗ2564 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2564 9 hyp₃₆ₗ2564 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2563 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2561 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₆ₗ2559 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2559 9 hyp₃₆ₗ2559 ≤-refl
                 , leaf 1 3 A₃₆ₗ2558 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2558 9 hyp₃₆ₗ2558 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2556 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2554 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2553 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2552 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2552 9 hyp₃₆ₗ2552 ≤-refl
                 , leaf 1 3 A₃₆ₗ2551 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2551 9 hyp₃₆ₗ2551 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2548 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2546 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2546 9 hyp₃₆ₗ2546 ≤-refl
              , leaf 1 3 A₃₆ₗ2545 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2545 9 hyp₃₆ₗ2545 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2544 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2543 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2540 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2539 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2538 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2538 9 hyp₃₆ₗ2538 ≤-refl
                 , leaf 1 3 A₃₆ₗ2537 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2537 9 hyp₃₆ₗ2537 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2536 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2535 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2534 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2533 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2532 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2532 9 hyp₃₆ₗ2532 ≤-refl
              , leaf 1 3 A₃₆ₗ2531 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2531 9 hyp₃₆ₗ2531 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2528 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2526 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2525 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2525 9 hyp₃₆ₗ2525 ≤-refl
              , leaf 1 3 A₃₆ₗ2524 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2524 9 hyp₃₆ₗ2524 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2522 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2520 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2519 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2518 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2515 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2514 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2513 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2512 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2509 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2508 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2507 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2506 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2501 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2500 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2499 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2498 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2497 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2497 9 hyp₃₆ₗ2497 ≤-refl
                 , leaf 1 3 A₃₆ₗ2496 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2496 9 hyp₃₆ₗ2496 ≤-refl
                 , leaf 1 3 A₃₆ₗ2495 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2495 9 hyp₃₆ₗ2495 ≤-refl
                 , leaf 1 3 A₃₆ₗ2494 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2494 9 hyp₃₆ₗ2494 ≤-refl
                 , leaf 1 3 A₃₆ₗ2493 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2493 9 hyp₃₆ₗ2493 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2492 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2488 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2487 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₃₆ₗ2486 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2486 9 hyp₃₆ₗ2486 ≤-refl
                    , leaf 1 3 A₃₆ₗ2485 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2485 9 hyp₃₆ₗ2485 ≤-refl
                    , leaf 1 3 A₃₆ₗ2484 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2484 9 hyp₃₆ₗ2484 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2483 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2482 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₆ₗ2479 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2479 9 hyp₃₆ₗ2479 ≤-refl
                 , leaf 1 3 A₃₆ₗ2478 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2478 9 hyp₃₆ₗ2478 ≤-refl
                 , leaf 1 3 A₃₆ₗ2477 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2477 9 hyp₃₆ₗ2477 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2475 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2472 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2471 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2471 9 hyp₃₆ₗ2471 ≤-refl
                 , leaf 1 3 A₃₆ₗ2470 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2470 9 hyp₃₆ₗ2470 ≤-refl
                 , leaf 1 3 A₃₆ₗ2469 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2469 9 hyp₃₆ₗ2469 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2465 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2464 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2464 9 hyp₃₆ₗ2464 ≤-refl
              , leaf 1 3 A₃₆ₗ2463 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2463 9 hyp₃₆ₗ2463 ≤-refl
              , leaf 1 3 A₃₆ₗ2462 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2462 9 hyp₃₆ₗ2462 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2457 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2456 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2456 9 hyp₃₆ₗ2456 ≤-refl
              , leaf 1 3 A₃₆ₗ2455 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2455 9 hyp₃₆ₗ2455 ≤-refl
              , leaf 1 3 A₃₆ₗ2454 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2454 9 hyp₃₆ₗ2454 ≤-refl
              , leaf 1 3 A₃₆ₗ2453 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2453 9 hyp₃₆ₗ2453 ≤-refl
              , leaf 1 3 A₃₆ₗ2452 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2452 9 hyp₃₆ₗ2452 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2451 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2447 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2445 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2445 9 hyp₃₆ₗ2445 ≤-refl
                 , leaf 1 3 A₃₆ₗ2444 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2444 9 hyp₃₆ₗ2444 ≤-refl
                 , leaf 1 3 A₃₆ₗ2443 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2443 9 hyp₃₆ₗ2443 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2438 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2438 9 hyp₃₆ₗ2438 ≤-refl
              , leaf 1 3 A₃₆ₗ2437 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2437 9 hyp₃₆ₗ2437 ≤-refl
              , leaf 1 3 A₃₆ₗ2436 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2436 9 hyp₃₆ₗ2436 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2435 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2434 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2433 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2432 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2431 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2430 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2430 9 hyp₃₆ₗ2430 ≤-refl
              , leaf 1 3 A₃₆ₗ2429 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2429 9 hyp₃₆ₗ2429 ≤-refl
              , leaf 1 3 A₃₆ₗ2428 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2428 9 hyp₃₆ₗ2428 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2425 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2424 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2423 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2423 9 hyp₃₆ₗ2423 ≤-refl
           , leaf 1 3 A₃₆ₗ2422 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2422 9 hyp₃₆ₗ2422 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2421 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2419 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2418 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2417 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2415 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2414 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2413 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2412 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2411 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2410 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2410 9 hyp₃₆ₗ2410 ≤-refl
              , leaf 1 3 A₃₆ₗ2409 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2409 9 hyp₃₆ₗ2409 ≤-refl
              , leaf 1 3 A₃₆ₗ2408 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2408 9 hyp₃₆ₗ2408 ≤-refl
              , leaf 1 3 A₃₆ₗ2407 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2407 9 hyp₃₆ₗ2407 ≤-refl
              , leaf 1 3 A₃₆ₗ2406 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2406 9 hyp₃₆ₗ2406 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2405 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2404 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2403 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2402 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2401 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2400 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2399 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2399 9 hyp₃₆ₗ2399 ≤-refl
                 , leaf 1 3 A₃₆ₗ2398 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2398 9 hyp₃₆ₗ2398 ≤-refl
                 , leaf 1 3 A₃₆ₗ2397 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2397 9 hyp₃₆ₗ2397 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2394 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2393 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2392 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2392 9 hyp₃₆ₗ2392 ≤-refl
              , leaf 1 3 A₃₆ₗ2391 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2391 9 hyp₃₆ₗ2391 ≤-refl
              , leaf 1 3 A₃₆ₗ2390 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2390 9 hyp₃₆ₗ2390 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2389 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2388 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2387 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2386 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2385 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2384 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2384 9 hyp₃₆ₗ2384 ≤-refl
              , leaf 1 3 A₃₆ₗ2383 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2383 9 hyp₃₆ₗ2383 ≤-refl
              , leaf 1 3 A₃₆ₗ2382 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2382 9 hyp₃₆ₗ2382 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2381 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2379 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2377 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2377 9 hyp₃₆ₗ2377 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2375 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2375 9 hyp₃₆ₗ2375 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2370 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2370 9 hyp₃₆ₗ2370 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2369 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2366 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2365 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ2364 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2364 9 hyp₃₆ₗ2364 ≤-refl
           , leaf 1 3 A₃₆ₗ2363 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2363 9 hyp₃₆ₗ2363 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2362 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2361 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2361 9 hyp₃₆ₗ2361 ≤-refl
              , leaf 1 3 A₃₆ₗ2360 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2360 9 hyp₃₆ₗ2360 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2359 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2357 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2356 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2355 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2355 9 hyp₃₆ₗ2355 ≤-refl
           , leaf 1 3 A₃₆ₗ2354 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2354 9 hyp₃₆ₗ2354 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2353 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2349 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2348 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2347 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2346 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2346 9 hyp₃₆ₗ2346 ≤-refl
                 , leaf 1 3 A₃₆ₗ2345 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2345 9 hyp₃₆ₗ2345 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2342 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2340 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2340 9 hyp₃₆ₗ2340 ≤-refl
              , leaf 1 3 A₃₆ₗ2339 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2339 9 hyp₃₆ₗ2339 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2338 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2337 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2336 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2334 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2333 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2333 9 hyp₃₆ₗ2333 ≤-refl
              , leaf 1 3 A₃₆ₗ2332 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2332 9 hyp₃₆ₗ2332 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2331 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2330 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2327 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2326 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2326 9 hyp₃₆ₗ2326 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2324 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2321 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2321 9 hyp₃₆ₗ2321 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2320 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2319 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2318 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2316 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2315 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2314 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2314 9 hyp₃₆ₗ2314 ≤-refl
              , leaf 1 3 A₃₆ₗ2313 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2313 9 hyp₃₆ₗ2313 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2309 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2308 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2308 9 hyp₃₆ₗ2308 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2307 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2299 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ2297 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2297 9 hyp₃₆ₗ2297 ≤-refl
           , leaf 1 3 A₃₆ₗ2296 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2296 9 hyp₃₆ₗ2296 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2291 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2290 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2289 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2288 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2282 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2281 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2279 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2277 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2276 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₃₆ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₆ₗ2272 10 hyp₃₆ₚ10 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2271 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2270 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2269 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2268 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2268 9 hyp₃₆ₗ2268 ≤-refl
                 , leaf 1 3 A₃₆ₗ2267 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2267 9 hyp₃₆ₗ2267 ≤-refl
                 , leaf 1 3 A₃₆ₗ2266 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2266 9 hyp₃₆ₗ2266 ≤-refl
                 , leaf 1 3 A₃₆ₗ2265 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2265 9 hyp₃₆ₗ2265 ≤-refl
                 , leaf 1 3 A₃₆ₗ2264 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2264 9 hyp₃₆ₗ2264 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2263 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2262 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2259 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2259 9 hyp₃₆ₗ2259 ≤-refl
              , leaf 1 3 A₃₆ₗ2258 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2258 9 hyp₃₆ₗ2258 ≤-refl
              , leaf 1 3 A₃₆ₗ2257 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2257 9 hyp₃₆ₗ2257 ≤-refl
              , leaf 1 3 A₃₆ₗ2256 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2256 9 hyp₃₆ₗ2256 ≤-refl
              , leaf 1 3 A₃₆ₗ2255 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2255 9 hyp₃₆ₗ2255 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2254 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2253 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2252 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2250 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2248 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2248 9 hyp₃₆ₗ2248 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2247 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₃₆ₗ2246 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2246 9 hyp₃₆ₗ2246 ≤-refl
                    , leaf 1 3 A₃₆ₗ2245 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2245 9 hyp₃₆ₗ2245 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2244 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2243 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2242 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2241 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₆ₗ2240 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2240 9 hyp₃₆ₗ2240 ≤-refl
                 , leaf 1 3 A₃₆ₗ2239 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2239 9 hyp₃₆ₗ2239 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2235 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2234 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2234 9 hyp₃₆ₗ2234 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2233 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2232 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2232 9 hyp₃₆ₗ2232 ≤-refl
                 , leaf 1 3 A₃₆ₗ2231 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2231 9 hyp₃₆ₗ2231 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2228 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2226 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2226 9 hyp₃₆ₗ2226 ≤-refl
              , leaf 1 3 A₃₆ₗ2225 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2225 9 hyp₃₆ₗ2225 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2221 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2219 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2219 9 hyp₃₆ₗ2219 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2217 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2217 9 hyp₃₆ₗ2217 ≤-refl
                 , leaf 1 3 A₃₆ₗ2216 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2216 9 hyp₃₆ₗ2216 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2211 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2211 9 hyp₃₆ₗ2211 ≤-refl
              , leaf 1 3 A₃₆ₗ2210 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2210 9 hyp₃₆ₗ2210 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2207 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2206 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2205 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2205 9 hyp₃₆ₗ2205 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2204 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2203 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2203 9 hyp₃₆ₗ2203 ≤-refl
              , leaf 1 3 A₃₆ₗ2202 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2202 9 hyp₃₆ₗ2202 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2196 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2196 9 hyp₃₆ₗ2196 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2195 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2193 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2192 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2191 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2191 9 hyp₃₆ₗ2191 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2185 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2184 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2184 9 hyp₃₆ₗ2184 ≤-refl
              , leaf 1 3 A₃₆ₗ2183 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2183 9 hyp₃₆ₗ2183 ≤-refl
              , leaf 1 3 A₃₆ₗ2182 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2182 9 hyp₃₆ₗ2182 ≤-refl
              , leaf 1 3 A₃₆ₗ2181 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2181 9 hyp₃₆ₗ2181 ≤-refl
              , leaf 1 3 A₃₆ₗ2180 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2180 9 hyp₃₆ₗ2180 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2178 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2175 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2175 9 hyp₃₆ₗ2175 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2174 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2173 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2173 9 hyp₃₆ₗ2173 ≤-refl
              , leaf 1 3 A₃₆ₗ2172 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2172 9 hyp₃₆ₗ2172 ≤-refl
              , leaf 1 3 A₃₆ₗ2171 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2171 9 hyp₃₆ₗ2171 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2166 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2166 9 hyp₃₆ₗ2166 ≤-refl
           , leaf 1 3 A₃₆ₗ2165 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2165 9 hyp₃₆ₗ2165 ≤-refl
           , leaf 1 3 A₃₆ₗ2164 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2164 9 hyp₃₆ₗ2164 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2160 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2157 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2157 9 hyp₃₆ₗ2157 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2156 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2155 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2155 9 hyp₃₆ₗ2155 ≤-refl
                 , leaf 1 3 A₃₆ₗ2154 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2154 9 hyp₃₆ₗ2154 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2152 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2149 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2149 9 hyp₃₆ₗ2149 ≤-refl
              , leaf 1 3 A₃₆ₗ2148 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2148 9 hyp₃₆ₗ2148 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2145 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2143 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2143 9 hyp₃₆ₗ2143 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2142 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2141 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2141 9 hyp₃₆ₗ2141 ≤-refl
              , leaf 1 3 A₃₆ₗ2140 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2140 9 hyp₃₆ₗ2140 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2136 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2135 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2135 9 hyp₃₆ₗ2135 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2134 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2131 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2126 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2125 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2124 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2122 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2122 9 hyp₃₆ₗ2122 ≤-refl
                 , leaf 1 3 A₃₆ₗ2121 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2121 9 hyp₃₆ₗ2121 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2116 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2116 9 hyp₃₆ₗ2116 ≤-refl
              , leaf 1 3 A₃₆ₗ2115 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2115 9 hyp₃₆ₗ2115 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2109 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2109 9 hyp₃₆ₗ2109 ≤-refl
              , leaf 1 3 A₃₆ₗ2108 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2108 9 hyp₃₆ₗ2108 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2106 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2103 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2103 9 hyp₃₆ₗ2103 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2102 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2099 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2098 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2097 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2096 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2095 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2094 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2093 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2092 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2091 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2091 9 hyp₃₆ₗ2091 ≤-refl
              , leaf 1 3 A₃₆ₗ2090 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2090 9 hyp₃₆ₗ2090 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2089 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2088 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2087 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2086 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2085 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2085 9 hyp₃₆ₗ2085 ≤-refl
           , leaf 1 3 A₃₆ₗ2084 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2084 9 hyp₃₆ₗ2084 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2083 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2082 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2081 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2080 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2079 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2078 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2077 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2077 9 hyp₃₆ₗ2077 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2076 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2075 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2074 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2073 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2072 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2072 9 hyp₃₆ₗ2072 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2071 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2070 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2069 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2068 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2067 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2066 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2065 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2064 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2063 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2062 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2061 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2060 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2059 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2058 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2057 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2056 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2055 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2054 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2053 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2052 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2051 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2050 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2049 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2048 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2047 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2046 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2045 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2044 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2044 9 hyp₃₆ₗ2044 ≤-refl
                 , leaf 1 3 A₃₆ₗ2043 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2043 9 hyp₃₆ₗ2043 ≤-refl
                 , leaf 1 3 A₃₆ₗ2042 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2042 9 hyp₃₆ₗ2042 ≤-refl
                 , leaf 1 3 A₃₆ₗ2041 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2041 9 hyp₃₆ₗ2041 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2040 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2039 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2038 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2037 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2036 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2036 9 hyp₃₆ₗ2036 ≤-refl
              , leaf 1 3 A₃₆ₗ2035 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2035 9 hyp₃₆ₗ2035 ≤-refl
              , leaf 1 3 A₃₆ₗ2034 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2034 9 hyp₃₆ₗ2034 ≤-refl
              , leaf 1 3 A₃₆ₗ2033 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2033 9 hyp₃₆ₗ2033 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2032 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2031 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2030 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2029 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2028 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2027 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ2026 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2026 9 hyp₃₆ₗ2026 ≤-refl
                 , leaf 1 3 A₃₆ₗ2025 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2025 9 hyp₃₆ₗ2025 ≤-refl
                 , leaf 1 3 A₃₆ₗ2024 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2024 9 hyp₃₆ₗ2024 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2023 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2022 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2021 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2020 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ2019 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2019 9 hyp₃₆ₗ2019 ≤-refl
              , leaf 1 3 A₃₆ₗ2018 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2018 9 hyp₃₆ₗ2018 ≤-refl
              , leaf 1 3 A₃₆ₗ2017 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2017 9 hyp₃₆ₗ2017 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2016 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2015 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2014 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2013 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2012 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2011 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2011 9 hyp₃₆ₗ2011 ≤-refl
              , leaf 1 3 A₃₆ₗ2010 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2010 9 hyp₃₆ₗ2010 ≤-refl
              , leaf 1 3 A₃₆ₗ2009 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2009 9 hyp₃₆ₗ2009 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2008 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2007 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2006 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2005 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ2004 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2004 9 hyp₃₆ₗ2004 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ2003 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ2002 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ2002 9 hyp₃₆ₗ2002 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2001 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2000 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1999 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1998 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1997 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1997 9 hyp₃₆ₗ1997 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1996 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1995 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1994 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1993 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1992 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1991 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1990 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1990 9 hyp₃₆ₗ1990 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1989 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1988 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1988 9 hyp₃₆ₗ1988 ≤-refl
                 , leaf 1 3 A₃₆ₗ1987 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1987 9 hyp₃₆ₗ1987 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1986 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1985 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1984 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1983 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1982 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1982 9 hyp₃₆ₗ1982 ≤-refl
              , leaf 1 3 A₃₆ₗ1981 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1981 9 hyp₃₆ₗ1981 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1980 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1979 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1978 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1977 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1976 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1976 9 hyp₃₆ₗ1976 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1975 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1974 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1974 9 hyp₃₆ₗ1974 ≤-refl
              , leaf 1 3 A₃₆ₗ1973 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1973 9 hyp₃₆ₗ1973 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1972 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1971 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1970 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1969 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1968 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1968 9 hyp₃₆ₗ1968 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1967 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1966 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1965 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1964 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1963 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1962 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1961 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1960 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1959 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1958 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1957 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1956 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1955 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1955 9 hyp₃₆ₗ1955 ≤-refl
                 , leaf 1 3 A₃₆ₗ1954 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1954 9 hyp₃₆ₗ1954 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1953 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1952 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1951 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1950 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1949 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1949 9 hyp₃₆ₗ1949 ≤-refl
              , leaf 1 3 A₃₆ₗ1948 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1948 9 hyp₃₆ₗ1948 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1947 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1946 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1945 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1944 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1943 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1942 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1942 9 hyp₃₆ₗ1942 ≤-refl
              , leaf 1 3 A₃₆ₗ1941 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1941 9 hyp₃₆ₗ1941 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1940 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1939 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1938 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1937 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1936 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1935 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1934 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1933 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1932 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1931 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1930 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1929 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1928 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1927 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1926 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1925 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1924 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1923 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1922 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1921 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1920 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1919 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1918 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1917 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1916 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1915 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1915 9 hyp₃₆ₗ1915 ≤-refl
              , leaf 1 3 A₃₆ₗ1914 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1914 9 hyp₃₆ₗ1914 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1913 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1912 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1911 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1910 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1909 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1909 9 hyp₃₆ₗ1909 ≤-refl
           , leaf 1 3 A₃₆ₗ1908 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1908 9 hyp₃₆ₗ1908 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1907 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1906 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1905 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1904 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1903 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1902 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1902 9 hyp₃₆ₗ1902 ≤-refl
           , leaf 1 3 A₃₆ₗ1901 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1901 9 hyp₃₆ₗ1901 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1900 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1899 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1898 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1897 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1896 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1895 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1894 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1893 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1892 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1891 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1890 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1889 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1888 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1887 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1886 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1885 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1884 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1883 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1882 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1881 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1880 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1879 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1878 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1877 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1876 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1875 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1874 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1874 9 hyp₃₆ₗ1874 ≤-refl
              , leaf 1 3 A₃₆ₗ1873 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1873 9 hyp₃₆ₗ1873 ≤-refl
              , leaf 1 3 A₃₆ₗ1872 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1872 9 hyp₃₆ₗ1872 ≤-refl
              , leaf 1 3 A₃₆ₗ1871 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1871 9 hyp₃₆ₗ1871 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1870 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1869 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1868 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1867 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1866 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1866 9 hyp₃₆ₗ1866 ≤-refl
           , leaf 1 3 A₃₆ₗ1865 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1865 9 hyp₃₆ₗ1865 ≤-refl
           , leaf 1 3 A₃₆ₗ1864 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1864 9 hyp₃₆ₗ1864 ≤-refl
           , leaf 1 3 A₃₆ₗ1863 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1863 9 hyp₃₆ₗ1863 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1862 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1861 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1860 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1859 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1858 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1857 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1856 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1856 9 hyp₃₆ₗ1856 ≤-refl
              , leaf 1 3 A₃₆ₗ1855 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1855 9 hyp₃₆ₗ1855 ≤-refl
              , leaf 1 3 A₃₆ₗ1854 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1854 9 hyp₃₆ₗ1854 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1853 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1852 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1851 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1850 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1849 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1849 9 hyp₃₆ₗ1849 ≤-refl
           , leaf 1 3 A₃₆ₗ1848 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1848 9 hyp₃₆ₗ1848 ≤-refl
           , leaf 1 3 A₃₆ₗ1847 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1847 9 hyp₃₆ₗ1847 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1846 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1845 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1844 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1843 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1842 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1841 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1841 9 hyp₃₆ₗ1841 ≤-refl
           , leaf 1 3 A₃₆ₗ1840 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1840 9 hyp₃₆ₗ1840 ≤-refl
           , leaf 1 3 A₃₆ₗ1839 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1839 9 hyp₃₆ₗ1839 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1838 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1837 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1836 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1835 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1834 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1834 9 hyp₃₆ₗ1834 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1833 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1832 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1832 9 hyp₃₆ₗ1832 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1831 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1830 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1829 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1828 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1827 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1827 9 hyp₃₆ₗ1827 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1826 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1825 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1824 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1823 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1822 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1821 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1820 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1820 9 hyp₃₆ₗ1820 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1819 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1818 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1818 9 hyp₃₆ₗ1818 ≤-refl
              , leaf 1 3 A₃₆ₗ1817 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1817 9 hyp₃₆ₗ1817 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1816 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1815 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1814 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1813 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1812 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1812 9 hyp₃₆ₗ1812 ≤-refl
           , leaf 1 3 A₃₆ₗ1811 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1811 9 hyp₃₆ₗ1811 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1810 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1809 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1808 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1807 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1806 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1806 9 hyp₃₆ₗ1806 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1805 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1804 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1804 9 hyp₃₆ₗ1804 ≤-refl
           , leaf 1 3 A₃₆ₗ1803 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1803 9 hyp₃₆ₗ1803 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1802 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1801 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1800 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1799 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1798 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1798 9 hyp₃₆ₗ1798 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1797 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1796 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1795 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1794 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1793 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1792 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1791 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1790 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1789 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1788 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1787 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1786 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1785 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1785 9 hyp₃₆ₗ1785 ≤-refl
              , leaf 1 3 A₃₆ₗ1784 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1784 9 hyp₃₆ₗ1784 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1783 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1782 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1781 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1780 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1779 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1779 9 hyp₃₆ₗ1779 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1778 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1777 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1776 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1775 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1774 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1773 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1772 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1771 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1770 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1769 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1768 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1767 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1767 9 hyp₃₆ₗ1767 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1766 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1765 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1764 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1763 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1762 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1762 9 hyp₃₆ₗ1762 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1761 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1760 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1759 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1758 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1757 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1756 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1755 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1754 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1753 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1752 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1751 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1750 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1749 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1748 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1747 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1746 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1745 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1744 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1743 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1742 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1741 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1740 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1739 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1738 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1737 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1736 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1736 9 hyp₃₆ₗ1736 ≤-refl
           , leaf 1 3 A₃₆ₗ1735 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1735 9 hyp₃₆ₗ1735 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1733 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1732 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1731 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1730 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1730 9 hyp₃₆ₗ1730 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1729 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1728 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1727 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1726 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1725 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1724 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1723 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1722 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1721 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1720 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1719 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1718 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1718 9 hyp₃₆ₗ1718 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1717 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1716 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1715 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1714 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1713 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1713 9 hyp₃₆ₗ1713 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1712 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1710 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1709 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1708 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1707 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1706 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1705 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1704 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1702 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1701 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1700 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1699 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1698 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1697 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1696 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1694 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1693 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1692 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1690 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

