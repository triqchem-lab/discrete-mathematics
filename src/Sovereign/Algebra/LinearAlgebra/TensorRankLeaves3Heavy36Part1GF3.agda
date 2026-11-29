{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36Part1GF3
-- M55 重条目分册 36 的树的第 1 部分（928 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy36DataGF3; 主模块 TensorRankLeaves3Heavy36GF3 把各部分接回去并给出 V₃₆-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36Part1GF3 where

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
-- 树的第 1 部分: 928 片叶子, 2 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (10), 350 片叶子
--   叶 762: 路径 (10, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ762 : Fin 3 → Fin 1
s₃₆ₗ762 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 763: 路径 (10, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ763 : Fin 3 → Fin 1
s₃₆ₗ763 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 764: 路径 (10, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ764 : Fin 3 → Fin 1
s₃₆ₗ764 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 765: 路径 (10, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ765 : Fin 3 → Fin 1
s₃₆ₗ765 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 766: 路径 (10, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ766 : Fin 3 → Fin 1
s₃₆ₗ766 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 767: 路径 (10, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ767 : Fin 3 → Fin 1
s₃₆ₗ767 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 768: 路径 (10, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ768 : Fin 3 → Fin 1
s₃₆ₗ768 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 769: 路径 (10, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ769 : Fin 3 → Fin 1
s₃₆ₗ769 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 770: 路径 (10, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ770 : Fin 2 → Fin 1
s₃₆ₗ770 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 771: 路径 (10, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ771 : Fin 3 → Fin 1
s₃₆ₗ771 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 772: 路径 (10, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ772 : Fin 3 → Fin 1
s₃₆ₗ772 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 773: 路径 (10, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ773 : Fin 3 → Fin 1
s₃₆ₗ773 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 774: 路径 (10, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ774 : Fin 3 → Fin 1
s₃₆ₗ774 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 775: 路径 (10, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ775 : Fin 3 → Fin 1
s₃₆ₗ775 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 776: 路径 (10, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ776 : Fin 3 → Fin 1
s₃₆ₗ776 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 777: 路径 (10, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ777 : Fin 3 → Fin 1
s₃₆ₗ777 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 778: 路径 (10, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ778 : Fin 3 → Fin 1
s₃₆ₗ778 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 779: 路径 (10, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ779 : Fin 2 → Fin 1
s₃₆ₗ779 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 780: 路径 (10, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ780 : Fin 2 → Fin 1
s₃₆ₗ780 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 781: 路径 (10, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ781 : Fin 3 → Fin 1
s₃₆ₗ781 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 782: 路径 (10, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ782 : Fin 3 → Fin 1
s₃₆ₗ782 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 783: 路径 (10, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ783 : Fin 3 → Fin 1
s₃₆ₗ783 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 784: 路径 (10, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ784 : Fin 3 → Fin 1
s₃₆ₗ784 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 785: 路径 (10, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ785 : Fin 3 → Fin 1
s₃₆ₗ785 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 786: 路径 (10, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ786 : Fin 3 → Fin 1
s₃₆ₗ786 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 787: 路径 (10, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ787 : Fin 3 → Fin 1
s₃₆ₗ787 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 788: 路径 (10, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ788 : Fin 3 → Fin 1
s₃₆ₗ788 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 789: 路径 (10, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ789 : Fin 2 → Fin 1
s₃₆ₗ789 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 790: 路径 (10, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ790 : Fin 3 → Fin 1
s₃₆ₗ790 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 791: 路径 (10, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ791 : Fin 3 → Fin 1
s₃₆ₗ791 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 792: 路径 (10, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ792 : Fin 3 → Fin 1
s₃₆ₗ792 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 793: 路径 (10, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ793 : Fin 3 → Fin 1
s₃₆ₗ793 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 794: 路径 (10, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ794 : Fin 3 → Fin 1
s₃₆ₗ794 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 795: 路径 (10, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ795 : Fin 3 → Fin 1
s₃₆ₗ795 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 796: 路径 (10, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ796 : Fin 3 → Fin 1
s₃₆ₗ796 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 797: 路径 (10, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ797 : Fin 3 → Fin 1
s₃₆ₗ797 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 798: 路径 (10, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ798 : Fin 2 → Fin 1
s₃₆ₗ798 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 799: 路径 (10, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ799 : Fin 2 → Fin 1
s₃₆ₗ799 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 800: 路径 (10, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ800 : Fin 2 → Fin 1
s₃₆ₗ800 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 801: 路径 (10, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ801 : Fin 3 → Fin 1
s₃₆ₗ801 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 802: 路径 (10, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ802 : Fin 3 → Fin 1
s₃₆ₗ802 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 803: 路径 (10, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ803 : Fin 3 → Fin 1
s₃₆ₗ803 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 804: 路径 (10, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ804 : Fin 3 → Fin 1
s₃₆ₗ804 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 805: 路径 (10, 5, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ805 : Fin 1 → Fin 3 → Trit
A₃₆ₗ805 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ805 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ805 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ805 fzero fzero = refl
orth₃₆ₗ805 fzero (fsuc fzero) = refl
orth₃₆ₗ805 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ805 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ805 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ805 = line-bound≡ B₃₆ A₃₆ₗ805 9 refl

--   叶 806: 路径 (10, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ806 : Fin 3 → Fin 1
s₃₆ₗ806 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 807: 路径 (10, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ807 : Fin 3 → Fin 1
s₃₆ₗ807 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 808: 路径 (10, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ808 : Fin 3 → Fin 1
s₃₆ₗ808 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 809: 路径 (10, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ809 : Fin 3 → Fin 1
s₃₆ₗ809 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 810: 路径 (10, 5, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ810 : Fin 1 → Fin 3 → Trit
A₃₆ₗ810 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ810 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ810 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ810 fzero fzero = refl
orth₃₆ₗ810 fzero (fsuc fzero) = refl
orth₃₆ₗ810 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ810 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ810 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ810 = line-bound≡ B₃₆ A₃₆ₗ810 9 refl

--   叶 811: 路径 (10, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ811 : Fin 2 → Fin 1
s₃₆ₗ811 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 812: 路径 (10, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ812 : Fin 3 → Fin 1
s₃₆ₗ812 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 813: 路径 (10, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ813 : Fin 3 → Fin 1
s₃₆ₗ813 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 814: 路径 (10, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ814 : Fin 3 → Fin 1
s₃₆ₗ814 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 815: 路径 (10, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ815 : Fin 3 → Fin 1
s₃₆ₗ815 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 816: 路径 (10, 5, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ816 : Fin 1 → Fin 3 → Trit
A₃₆ₗ816 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ816 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ816 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ816 fzero fzero = refl
orth₃₆ₗ816 fzero (fsuc fzero) = refl
orth₃₆ₗ816 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ816 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ816 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ816 = line-bound≡ B₃₆ A₃₆ₗ816 9 refl

--   叶 817: 路径 (10, 5, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ817 : Fin 3 → Fin 1
s₃₆ₗ817 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 818: 路径 (10, 5, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ818 : Fin 3 → Fin 1
s₃₆ₗ818 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 819: 路径 (10, 5, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ819 : Fin 3 → Fin 1
s₃₆ₗ819 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 820: 路径 (10, 5, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ820 : Fin 3 → Fin 1
s₃₆ₗ820 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 821: 路径 (10, 5, 4, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ821 : Fin 1 → Fin 3 → Trit
A₃₆ₗ821 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ821 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ821 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ821 fzero fzero = refl
orth₃₆ₗ821 fzero (fsuc fzero) = refl
orth₃₆ₗ821 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ821 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ821 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ821 = line-bound≡ B₃₆ A₃₆ₗ821 9 refl

--   叶 822: 路径 (10, 5, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ822 : Fin 2 → Fin 1
s₃₆ₗ822 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 823: 路径 (10, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ823 : Fin 2 → Fin 1
s₃₆ₗ823 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 824: 路径 (10, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ824 : Fin 2 → Fin 1
s₃₆ₗ824 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 825: 路径 (10, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ825 : Fin 3 → Fin 1
s₃₆ₗ825 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 826: 路径 (10, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ826 : Fin 3 → Fin 1
s₃₆ₗ826 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 827: 路径 (10, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ827 : Fin 3 → Fin 1
s₃₆ₗ827 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 828: 路径 (10, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ828 : Fin 3 → Fin 1
s₃₆ₗ828 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 829: 路径 (10, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ829 : Fin 3 → Fin 1
s₃₆ₗ829 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 830: 路径 (10, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ830 : Fin 3 → Fin 1
s₃₆ₗ830 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 831: 路径 (10, 6, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ831 : Fin 3 → Fin 1
s₃₆ₗ831 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 832: 路径 (10, 6, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ832 : Fin 3 → Fin 1
s₃₆ₗ832 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 833: 路径 (10, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ833 : Fin 2 → Fin 1
s₃₆ₗ833 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 834: 路径 (10, 6, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ834 : Fin 1 → Fin 3 → Trit
A₃₆ₗ834 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ834 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ834 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ834 fzero fzero = refl
orth₃₆ₗ834 fzero (fsuc fzero) = refl
orth₃₆ₗ834 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ834 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ834 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ834 = line-bound≡ B₃₆ A₃₆ₗ834 9 refl

--   叶 835: 路径 (10, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ835 : Fin 3 → Fin 1
s₃₆ₗ835 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 836: 路径 (10, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ836 : Fin 3 → Fin 1
s₃₆ₗ836 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 837: 路径 (10, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ837 : Fin 3 → Fin 1
s₃₆ₗ837 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 838: 路径 (10, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ838 : Fin 3 → Fin 1
s₃₆ₗ838 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 839: 路径 (10, 6, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ839 : Fin 3 → Fin 1
s₃₆ₗ839 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 840: 路径 (10, 6, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ840 : Fin 3 → Fin 1
s₃₆ₗ840 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 841: 路径 (10, 6, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ841 : Fin 3 → Fin 1
s₃₆ₗ841 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 842: 路径 (10, 6, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ842 : Fin 3 → Fin 1
s₃₆ₗ842 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 843: 路径 (10, 6, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ843 : Fin 2 → Fin 1
s₃₆ₗ843 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 844: 路径 (10, 6, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ844 : Fin 1 → Fin 3 → Trit
A₃₆ₗ844 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ844 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ844 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ844 fzero fzero = refl
orth₃₆ₗ844 fzero (fsuc fzero) = refl
orth₃₆ₗ844 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ844 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ844 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ844 = line-bound≡ B₃₆ A₃₆ₗ844 9 refl

--   叶 845: 路径 (10, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ845 : Fin 2 → Fin 1
s₃₆ₗ845 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 846: 路径 (10, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ846 : Fin 3 → Fin 1
s₃₆ₗ846 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 847: 路径 (10, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ847 : Fin 3 → Fin 1
s₃₆ₗ847 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 848: 路径 (10, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ848 : Fin 3 → Fin 1
s₃₆ₗ848 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 849: 路径 (10, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ849 : Fin 3 → Fin 1
s₃₆ₗ849 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 850: 路径 (10, 6, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ850 : Fin 1 → Fin 3 → Trit
A₃₆ₗ850 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ850 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ850 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ850 fzero fzero = refl
orth₃₆ₗ850 fzero (fsuc fzero) = refl
orth₃₆ₗ850 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ850 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ850 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ850 = line-bound≡ B₃₆ A₃₆ₗ850 9 refl

--   叶 851: 路径 (10, 6, 5, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ851 : Fin 1 → Fin 3 → Trit
A₃₆ₗ851 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ851 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ851 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ851 fzero fzero = refl
orth₃₆ₗ851 fzero (fsuc fzero) = refl
orth₃₆ₗ851 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ851 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ851 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ851 = line-bound≡ B₃₆ A₃₆ₗ851 9 refl

--   叶 852: 路径 (10, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ852 : Fin 3 → Fin 1
s₃₆ₗ852 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 853: 路径 (10, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ853 : Fin 3 → Fin 1
s₃₆ₗ853 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 854: 路径 (10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ854 : Fin 3 → Fin 1
s₃₆ₗ854 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 855: 路径 (10, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ855 : Fin 3 → Fin 1
s₃₆ₗ855 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 856: 路径 (10, 6, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ856 : Fin 1 → Fin 3 → Trit
A₃₆ₗ856 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ856 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ856 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ856 fzero fzero = refl
orth₃₆ₗ856 fzero (fsuc fzero) = refl
orth₃₆ₗ856 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ856 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ856 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ856 = line-bound≡ B₃₆ A₃₆ₗ856 9 refl

--   叶 857: 路径 (10, 6, 5, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ857 : Fin 1 → Fin 3 → Trit
A₃₆ₗ857 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ857 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ857 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ857 fzero fzero = refl
orth₃₆ₗ857 fzero (fsuc fzero) = refl
orth₃₆ₗ857 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ857 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ857 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ857 = line-bound≡ B₃₆ A₃₆ₗ857 9 refl

--   叶 858: 路径 (10, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ858 : Fin 2 → Fin 1
s₃₆ₗ858 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 859: 路径 (10, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ859 : Fin 2 → Fin 1
s₃₆ₗ859 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 860: 路径 (10, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ860 : Fin 2 → Fin 1
s₃₆ₗ860 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 861: 路径 (10, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ861 : Fin 3 → Fin 1
s₃₆ₗ861 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 862: 路径 (10, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ862 : Fin 3 → Fin 1
s₃₆ₗ862 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 863: 路径 (10, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ863 : Fin 3 → Fin 1
s₃₆ₗ863 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 864: 路径 (10, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ864 : Fin 3 → Fin 1
s₃₆ₗ864 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 865: 路径 (10, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ865 : Fin 3 → Fin 1
s₃₆ₗ865 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 866: 路径 (10, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ866 : Fin 3 → Fin 1
s₃₆ₗ866 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 867: 路径 (10, 7, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ867 : Fin 3 → Fin 1
s₃₆ₗ867 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 868: 路径 (10, 7, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ868 : Fin 3 → Fin 1
s₃₆ₗ868 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 869: 路径 (10, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ869 : Fin 2 → Fin 1
s₃₆ₗ869 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 870: 路径 (10, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ870 : Fin 3 → Fin 1
s₃₆ₗ870 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 871: 路径 (10, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ871 : Fin 3 → Fin 1
s₃₆ₗ871 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 872: 路径 (10, 7, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ872 : Fin 3 → Fin 1
s₃₆ₗ872 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 873: 路径 (10, 7, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ873 : Fin 3 → Fin 1
s₃₆ₗ873 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 874: 路径 (10, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ874 : Fin 3 → Fin 1
s₃₆ₗ874 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 875: 路径 (10, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ875 : Fin 3 → Fin 1
s₃₆ₗ875 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 876: 路径 (10, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ876 : Fin 3 → Fin 1
s₃₆ₗ876 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 877: 路径 (10, 7, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ877 : Fin 3 → Fin 1
s₃₆ₗ877 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 878: 路径 (10, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ878 : Fin 2 → Fin 1
s₃₆ₗ878 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 879: 路径 (10, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ879 : Fin 2 → Fin 1
s₃₆ₗ879 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 880: 路径 (10, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ880 : Fin 3 → Fin 1
s₃₆ₗ880 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 881: 路径 (10, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ881 : Fin 3 → Fin 1
s₃₆ₗ881 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 882: 路径 (10, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ882 : Fin 3 → Fin 1
s₃₆ₗ882 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 883: 路径 (10, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ883 : Fin 3 → Fin 1
s₃₆ₗ883 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 884: 路径 (10, 7, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ884 : Fin 3 → Fin 1
s₃₆ₗ884 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 885: 路径 (10, 7, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ885 : Fin 3 → Fin 1
s₃₆ₗ885 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 886: 路径 (10, 7, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ886 : Fin 3 → Fin 1
s₃₆ₗ886 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 887: 路径 (10, 7, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ887 : Fin 3 → Fin 1
s₃₆ₗ887 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 888: 路径 (10, 7, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ888 : Fin 2 → Fin 1
s₃₆ₗ888 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 889: 路径 (10, 7, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ889 : Fin 3 → Fin 1
s₃₆ₗ889 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 890: 路径 (10, 7, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ890 : Fin 3 → Fin 1
s₃₆ₗ890 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 891: 路径 (10, 7, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ891 : Fin 3 → Fin 1
s₃₆ₗ891 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 892: 路径 (10, 7, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ892 : Fin 3 → Fin 1
s₃₆ₗ892 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 893: 路径 (10, 7, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ893 : Fin 3 → Fin 1
s₃₆ₗ893 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 894: 路径 (10, 7, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ894 : Fin 3 → Fin 1
s₃₆ₗ894 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 895: 路径 (10, 7, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ895 : Fin 3 → Fin 1
s₃₆ₗ895 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 896: 路径 (10, 7, 4, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ896 : Fin 3 → Fin 1
s₃₆ₗ896 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 897: 路径 (10, 7, 4, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ897 : Fin 2 → Fin 1
s₃₆ₗ897 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 898: 路径 (10, 7, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ898 : Fin 2 → Fin 1
s₃₆ₗ898 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 899: 路径 (10, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ899 : Fin 2 → Fin 1
s₃₆ₗ899 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 900: 路径 (10, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ900 : Fin 3 → Fin 1
s₃₆ₗ900 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 901: 路径 (10, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ901 : Fin 3 → Fin 1
s₃₆ₗ901 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 902: 路径 (10, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ902 : Fin 3 → Fin 1
s₃₆ₗ902 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 903: 路径 (10, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ903 : Fin 3 → Fin 1
s₃₆ₗ903 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 904: 路径 (10, 7, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ904 : Fin 1 → Fin 3 → Trit
A₃₆ₗ904 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ904 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ904 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ904 fzero fzero = refl
orth₃₆ₗ904 fzero (fsuc fzero) = refl
orth₃₆ₗ904 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ904 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ904 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ904 = line-bound≡ B₃₆ A₃₆ₗ904 9 refl

--   叶 905: 路径 (10, 7, 5, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ905 : Fin 1 → Fin 3 → Trit
A₃₆ₗ905 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ905 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ905 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ905 fzero fzero = refl
orth₃₆ₗ905 fzero (fsuc fzero) = refl
orth₃₆ₗ905 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ905 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ905 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ905 = line-bound≡ B₃₆ A₃₆ₗ905 9 refl

--   叶 906: 路径 (10, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ906 : Fin 3 → Fin 1
s₃₆ₗ906 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 907: 路径 (10, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ907 : Fin 3 → Fin 1
s₃₆ₗ907 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 908: 路径 (10, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ908 : Fin 3 → Fin 1
s₃₆ₗ908 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 909: 路径 (10, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ909 : Fin 3 → Fin 1
s₃₆ₗ909 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 910: 路径 (10, 7, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ910 : Fin 1 → Fin 3 → Trit
A₃₆ₗ910 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ910 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ910 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ910 fzero fzero = refl
orth₃₆ₗ910 fzero (fsuc fzero) = refl
orth₃₆ₗ910 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ910 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ910 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ910 = line-bound≡ B₃₆ A₃₆ₗ910 9 refl

--   叶 911: 路径 (10, 7, 5, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ911 : Fin 1 → Fin 3 → Trit
A₃₆ₗ911 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ911 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ911 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ911 fzero fzero = refl
orth₃₆ₗ911 fzero (fsuc fzero) = refl
orth₃₆ₗ911 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ911 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ911 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ911 = line-bound≡ B₃₆ A₃₆ₗ911 9 refl

--   叶 912: 路径 (10, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ912 : Fin 2 → Fin 1
s₃₆ₗ912 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 913: 路径 (10, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ913 : Fin 2 → Fin 1
s₃₆ₗ913 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 914: 路径 (10, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ914 : Fin 3 → Fin 1
s₃₆ₗ914 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 915: 路径 (10, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ915 : Fin 3 → Fin 1
s₃₆ₗ915 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 916: 路径 (10, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ916 : Fin 3 → Fin 1
s₃₆ₗ916 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 917: 路径 (10, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ917 : Fin 3 → Fin 1
s₃₆ₗ917 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 918: 路径 (10, 7, 6, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ918 : Fin 1 → Fin 3 → Trit
A₃₆ₗ918 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ918 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ918 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ918 fzero fzero = refl
orth₃₆ₗ918 fzero (fsuc fzero) = refl
orth₃₆ₗ918 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ918 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ918 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ918 = line-bound≡ B₃₆ A₃₆ₗ918 9 refl

--   叶 919: 路径 (10, 7, 6, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ919 : Fin 1 → Fin 3 → Trit
A₃₆ₗ919 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ919 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ919 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ919 fzero fzero = refl
orth₃₆ₗ919 fzero (fsuc fzero) = refl
orth₃₆ₗ919 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ919 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ919 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ919 = line-bound≡ B₃₆ A₃₆ₗ919 9 refl

--   叶 920: 路径 (10, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ920 : Fin 3 → Fin 1
s₃₆ₗ920 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 921: 路径 (10, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ921 : Fin 3 → Fin 1
s₃₆ₗ921 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 922: 路径 (10, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ922 : Fin 3 → Fin 1
s₃₆ₗ922 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 923: 路径 (10, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ923 : Fin 3 → Fin 1
s₃₆ₗ923 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 924: 路径 (10, 7, 6, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ924 : Fin 1 → Fin 3 → Trit
A₃₆ₗ924 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ924 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ924 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ924 fzero fzero = refl
orth₃₆ₗ924 fzero (fsuc fzero) = refl
orth₃₆ₗ924 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ924 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ924 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ924 = line-bound≡ B₃₆ A₃₆ₗ924 9 refl

--   叶 925: 路径 (10, 7, 6, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ925 : Fin 1 → Fin 3 → Trit
A₃₆ₗ925 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ925 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ925 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ925 fzero fzero = refl
orth₃₆ₗ925 fzero (fsuc fzero) = refl
orth₃₆ₗ925 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ925 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ925 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ925 = line-bound≡ B₃₆ A₃₆ₗ925 9 refl

--   叶 926: 路径 (10, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ926 : Fin 2 → Fin 1
s₃₆ₗ926 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 927: 路径 (10, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ927 : Fin 3 → Fin 1
s₃₆ₗ927 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 928: 路径 (10, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ928 : Fin 3 → Fin 1
s₃₆ₗ928 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 929: 路径 (10, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ929 : Fin 3 → Fin 1
s₃₆ₗ929 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 930: 路径 (10, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ930 : Fin 3 → Fin 1
s₃₆ₗ930 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 931: 路径 (10, 7, 6, 5, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ931 : Fin 1 → Fin 3 → Trit
A₃₆ₗ931 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ931 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ931 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ931 fzero fzero = refl
orth₃₆ₗ931 fzero (fsuc fzero) = refl
orth₃₆ₗ931 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ931 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ931 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ931 = line-bound≡ B₃₆ A₃₆ₗ931 9 refl

--   叶 932: 路径 (10, 7, 6, 5, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ932 : Fin 1 → Fin 3 → Trit
A₃₆ₗ932 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ932 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ932 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ932 fzero fzero = refl
orth₃₆ₗ932 fzero (fsuc fzero) = refl
orth₃₆ₗ932 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ932 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ932 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ932 = line-bound≡ B₃₆ A₃₆ₗ932 9 refl

--   叶 933: 路径 (10, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ933 : Fin 3 → Fin 1
s₃₆ₗ933 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 934: 路径 (10, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ934 : Fin 3 → Fin 1
s₃₆ₗ934 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 935: 路径 (10, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ935 : Fin 3 → Fin 1
s₃₆ₗ935 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 936: 路径 (10, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ936 : Fin 3 → Fin 1
s₃₆ₗ936 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 937: 路径 (10, 7, 6, 5, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ937 : Fin 1 → Fin 3 → Trit
A₃₆ₗ937 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ937 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ937 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ937 fzero fzero = refl
orth₃₆ₗ937 fzero (fsuc fzero) = refl
orth₃₆ₗ937 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ937 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ937 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ937 = line-bound≡ B₃₆ A₃₆ₗ937 9 refl

--   叶 938: 路径 (10, 7, 6, 5, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ938 : Fin 1 → Fin 3 → Trit
A₃₆ₗ938 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ938 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ938 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ938 fzero fzero = refl
orth₃₆ₗ938 fzero (fsuc fzero) = refl
orth₃₆ₗ938 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ938 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ938 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ938 = line-bound≡ B₃₆ A₃₆ₗ938 9 refl

--   叶 939: 路径 (10, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ939 : Fin 2 → Fin 1
s₃₆ₗ939 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 940: 路径 (10, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ940 : Fin 2 → Fin 1
s₃₆ₗ940 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 941: 路径 (10, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ941 : Fin 2 → Fin 1
s₃₆ₗ941 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 942: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ942 : Fin 2 → Fin 1
s₃₆ₗ942 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 943: 路径 (10, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ943 : Fin 3 → Fin 1
s₃₆ₗ943 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 944: 路径 (10, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ944 : Fin 3 → Fin 1
s₃₆ₗ944 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 945: 路径 (10, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ945 : Fin 3 → Fin 1
s₃₆ₗ945 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 946: 路径 (10, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ946 : Fin 3 → Fin 1
s₃₆ₗ946 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 947: 路径 (10, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ947 : Fin 3 → Fin 1
s₃₆ₗ947 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 948: 路径 (10, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ948 : Fin 3 → Fin 1
s₃₆ₗ948 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 949: 路径 (10, 8, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ949 : Fin 3 → Fin 1
s₃₆ₗ949 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 950: 路径 (10, 8, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ950 : Fin 3 → Fin 1
s₃₆ₗ950 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 951: 路径 (10, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ951 : Fin 2 → Fin 1
s₃₆ₗ951 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 952: 路径 (10, 8, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ952 : Fin 1 → Fin 3 → Trit
A₃₆ₗ952 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ952 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ952 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ952 fzero fzero = refl
orth₃₆ₗ952 fzero (fsuc fzero) = refl
orth₃₆ₗ952 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ952 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ952 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ952 = line-bound≡ B₃₆ A₃₆ₗ952 9 refl

--   叶 953: 路径 (10, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ953 : Fin 3 → Fin 1
s₃₆ₗ953 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 954: 路径 (10, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ954 : Fin 3 → Fin 1
s₃₆ₗ954 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 955: 路径 (10, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ955 : Fin 3 → Fin 1
s₃₆ₗ955 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 956: 路径 (10, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ956 : Fin 3 → Fin 1
s₃₆ₗ956 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 957: 路径 (10, 8, 4, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ957 : Fin 1 → Fin 3 → Trit
A₃₆ₗ957 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ957 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ957 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ957 fzero fzero = refl
orth₃₆ₗ957 fzero (fsuc fzero) = refl
orth₃₆ₗ957 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ957 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ957 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ957 = line-bound≡ B₃₆ A₃₆ₗ957 9 refl

--   叶 958: 路径 (10, 8, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ958 : Fin 1 → Fin 3 → Trit
A₃₆ₗ958 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ958 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ958 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ958 fzero fzero = refl
orth₃₆ₗ958 fzero (fsuc fzero) = refl
orth₃₆ₗ958 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ958 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ958 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ958 = line-bound≡ B₃₆ A₃₆ₗ958 9 refl

--   叶 959: 路径 (10, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ959 : Fin 2 → Fin 1
s₃₆ₗ959 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 960: 路径 (10, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ960 : Fin 3 → Fin 1
s₃₆ₗ960 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 961: 路径 (10, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ961 : Fin 3 → Fin 1
s₃₆ₗ961 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 962: 路径 (10, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ962 : Fin 3 → Fin 1
s₃₆ₗ962 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 963: 路径 (10, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ963 : Fin 3 → Fin 1
s₃₆ₗ963 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 964: 路径 (10, 8, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ964 : Fin 1 → Fin 3 → Trit
A₃₆ₗ964 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ964 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ964 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ964 fzero fzero = refl
orth₃₆ₗ964 fzero (fsuc fzero) = refl
orth₃₆ₗ964 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ964 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ964 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ964 = line-bound≡ B₃₆ A₃₆ₗ964 9 refl

--   叶 965: 路径 (10, 8, 5, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ965 : Fin 1 → Fin 3 → Trit
A₃₆ₗ965 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ965 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ965 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ965 fzero fzero = refl
orth₃₆ₗ965 fzero (fsuc fzero) = refl
orth₃₆ₗ965 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ965 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ965 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ965 = line-bound≡ B₃₆ A₃₆ₗ965 9 refl

--   叶 966: 路径 (10, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ966 : Fin 3 → Fin 1
s₃₆ₗ966 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 967: 路径 (10, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ967 : Fin 3 → Fin 1
s₃₆ₗ967 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 968: 路径 (10, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ968 : Fin 3 → Fin 1
s₃₆ₗ968 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 969: 路径 (10, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ969 : Fin 3 → Fin 1
s₃₆ₗ969 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 970: 路径 (10, 8, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ970 : Fin 1 → Fin 3 → Trit
A₃₆ₗ970 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ970 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ970 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ970 fzero fzero = refl
orth₃₆ₗ970 fzero (fsuc fzero) = refl
orth₃₆ₗ970 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ970 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ970 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ970 = line-bound≡ B₃₆ A₃₆ₗ970 9 refl

--   叶 971: 路径 (10, 8, 5, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ971 : Fin 1 → Fin 3 → Trit
A₃₆ₗ971 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ971 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ971 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ971 fzero fzero = refl
orth₃₆ₗ971 fzero (fsuc fzero) = refl
orth₃₆ₗ971 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ971 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ971 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ971 = line-bound≡ B₃₆ A₃₆ₗ971 9 refl

--   叶 972: 路径 (10, 8, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ972 : Fin 2 → Fin 1
s₃₆ₗ972 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 973: 路径 (10, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ973 : Fin 2 → Fin 1
s₃₆ₗ973 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 974: 路径 (10, 8, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ974 : Fin 1 → Fin 3 → Trit
A₃₆ₗ974 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ974 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ974 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ974 fzero fzero = refl
orth₃₆ₗ974 fzero (fsuc fzero) = refl
orth₃₆ₗ974 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ974 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ974 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ974 = line-bound≡ B₃₆ A₃₆ₗ974 9 refl

--   叶 975: 路径 (10, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ975 : Fin 3 → Fin 1
s₃₆ₗ975 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 976: 路径 (10, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ976 : Fin 3 → Fin 1
s₃₆ₗ976 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 977: 路径 (10, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ977 : Fin 3 → Fin 1
s₃₆ₗ977 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 978: 路径 (10, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ978 : Fin 3 → Fin 1
s₃₆ₗ978 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 979: 路径 (10, 8, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ979 : Fin 3 → Fin 1
s₃₆ₗ979 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 980: 路径 (10, 8, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ980 : Fin 3 → Fin 1
s₃₆ₗ980 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 981: 路径 (10, 8, 7, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ981 : Fin 3 → Fin 1
s₃₆ₗ981 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 982: 路径 (10, 8, 7, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ982 : Fin 3 → Fin 1
s₃₆ₗ982 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 983: 路径 (10, 8, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ983 : Fin 2 → Fin 1
s₃₆ₗ983 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 984: 路径 (10, 8, 7, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ984 : Fin 1 → Fin 3 → Trit
A₃₆ₗ984 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ984 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ984 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ984 fzero fzero = refl
orth₃₆ₗ984 fzero (fsuc fzero) = refl
orth₃₆ₗ984 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ984 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ984 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ984 = line-bound≡ B₃₆ A₃₆ₗ984 9 refl

--   叶 985: 路径 (10, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ985 : Fin 3 → Fin 1
s₃₆ₗ985 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 986: 路径 (10, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ986 : Fin 3 → Fin 1
s₃₆ₗ986 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 987: 路径 (10, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ987 : Fin 3 → Fin 1
s₃₆ₗ987 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 988: 路径 (10, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ988 : Fin 3 → Fin 1
s₃₆ₗ988 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 989: 路径 (10, 8, 7, 4, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ989 : Fin 1 → Fin 3 → Trit
A₃₆ₗ989 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ989 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ989 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ989 fzero fzero = refl
orth₃₆ₗ989 fzero (fsuc fzero) = refl
orth₃₆ₗ989 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ989 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ989 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ989 = line-bound≡ B₃₆ A₃₆ₗ989 9 refl

--   叶 990: 路径 (10, 8, 7, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ990 : Fin 1 → Fin 3 → Trit
A₃₆ₗ990 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ990 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ990 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ990 fzero fzero = refl
orth₃₆ₗ990 fzero (fsuc fzero) = refl
orth₃₆ₗ990 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ990 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ990 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ990 = line-bound≡ B₃₆ A₃₆ₗ990 9 refl

--   叶 991: 路径 (10, 8, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ991 : Fin 2 → Fin 1
s₃₆ₗ991 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 992: 路径 (10, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ992 : Fin 3 → Fin 1
s₃₆ₗ992 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 993: 路径 (10, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ993 : Fin 3 → Fin 1
s₃₆ₗ993 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 994: 路径 (10, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ994 : Fin 3 → Fin 1
s₃₆ₗ994 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 995: 路径 (10, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ995 : Fin 3 → Fin 1
s₃₆ₗ995 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 996: 路径 (10, 8, 7, 5, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ996 : Fin 1 → Fin 3 → Trit
A₃₆ₗ996 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ996 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ996 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ996 fzero fzero = refl
orth₃₆ₗ996 fzero (fsuc fzero) = refl
orth₃₆ₗ996 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ996 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ996 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ996 = line-bound≡ B₃₆ A₃₆ₗ996 9 refl

--   叶 997: 路径 (10, 8, 7, 5, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ997 : Fin 1 → Fin 3 → Trit
A₃₆ₗ997 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ997 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ997 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ997 fzero fzero = refl
orth₃₆ₗ997 fzero (fsuc fzero) = refl
orth₃₆ₗ997 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ997 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ997 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ997 = line-bound≡ B₃₆ A₃₆ₗ997 9 refl

--   叶 998: 路径 (10, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ998 : Fin 3 → Fin 1
s₃₆ₗ998 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 999: 路径 (10, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ999 : Fin 3 → Fin 1
s₃₆ₗ999 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1000: 路径 (10, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1000 : Fin 3 → Fin 1
s₃₆ₗ1000 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1001: 路径 (10, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1001 : Fin 3 → Fin 1
s₃₆ₗ1001 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1002: 路径 (10, 8, 7, 5, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1002 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1002 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1002 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1002 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1002 fzero fzero = refl
orth₃₆ₗ1002 fzero (fsuc fzero) = refl
orth₃₆ₗ1002 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1002 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1002 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1002 = line-bound≡ B₃₆ A₃₆ₗ1002 9 refl

--   叶 1003: 路径 (10, 8, 7, 5, 4, 3), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1003 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1003 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1003 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1003 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1003 fzero fzero = refl
orth₃₆ₗ1003 fzero (fsuc fzero) = refl
orth₃₆ₗ1003 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1003 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1003 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1003 = line-bound≡ B₃₆ A₃₆ₗ1003 9 refl

--   叶 1004: 路径 (10, 8, 7, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1004 : Fin 2 → Fin 1
s₃₆ₗ1004 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1005: 路径 (10, 8, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1005 : Fin 2 → Fin 1
s₃₆ₗ1005 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1006: 路径 (10, 8, 7, 6), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1006 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1006 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1006 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1006 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1006 fzero fzero = refl
orth₃₆ₗ1006 fzero (fsuc fzero) = refl
orth₃₆ₗ1006 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1006 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1006 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1006 = line-bound≡ B₃₆ A₃₆ₗ1006 9 refl

--   叶 1007: 路径 (10, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1007 : Fin 2 → Fin 1
s₃₆ₗ1007 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1008: 路径 (10, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1008 : Fin 2 → Fin 1
s₃₆ₗ1008 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1009: 路径 (10, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1009 : Fin 3 → Fin 1
s₃₆ₗ1009 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1010: 路径 (10, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1010 : Fin 3 → Fin 1
s₃₆ₗ1010 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1011: 路径 (10, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1011 : Fin 3 → Fin 1
s₃₆ₗ1011 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1012: 路径 (10, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1012 : Fin 3 → Fin 1
s₃₆ₗ1012 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1013: 路径 (10, 9, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1013 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1013 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1013 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1013 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1013 fzero fzero = refl
orth₃₆ₗ1013 fzero (fsuc fzero) = refl
orth₃₆ₗ1013 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1013 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1013 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1013 = line-bound≡ B₃₆ A₃₆ₗ1013 9 refl

--   叶 1014: 路径 (10, 9, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1014 : Fin 3 → Fin 1
s₃₆ₗ1014 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1015: 路径 (10, 9, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1015 : Fin 3 → Fin 1
s₃₆ₗ1015 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1016: 路径 (10, 9, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1016 : Fin 3 → Fin 1
s₃₆ₗ1016 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1017: 路径 (10, 9, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1017 : Fin 3 → Fin 1
s₃₆ₗ1017 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1018: 路径 (10, 9, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1018 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1018 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1018 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1018 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1018 fzero fzero = refl
orth₃₆ₗ1018 fzero (fsuc fzero) = refl
orth₃₆ₗ1018 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1018 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1018 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1018 = line-bound≡ B₃₆ A₃₆ₗ1018 9 refl

--   叶 1019: 路径 (10, 9, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1019 : Fin 2 → Fin 1
s₃₆ₗ1019 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1020: 路径 (10, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1020 : Fin 3 → Fin 1
s₃₆ₗ1020 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1021: 路径 (10, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1021 : Fin 3 → Fin 1
s₃₆ₗ1021 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1022: 路径 (10, 9, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1022 : Fin 3 → Fin 1
s₃₆ₗ1022 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1023: 路径 (10, 9, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1023 : Fin 3 → Fin 1
s₃₆ₗ1023 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1024: 路径 (10, 9, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1024 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1024 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1024 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1024 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1024 fzero fzero = refl
orth₃₆ₗ1024 fzero (fsuc fzero) = refl
orth₃₆ₗ1024 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1024 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1024 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1024 = line-bound≡ B₃₆ A₃₆ₗ1024 9 refl

--   叶 1025: 路径 (10, 9, 4, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1025 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1025 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1025 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1025 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1025 fzero fzero = refl
orth₃₆ₗ1025 fzero (fsuc fzero) = refl
orth₃₆ₗ1025 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1025 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1025 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1025 = line-bound≡ B₃₆ A₃₆ₗ1025 9 refl

--   叶 1026: 路径 (10, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1026 : Fin 2 → Fin 1
s₃₆ₗ1026 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1027: 路径 (10, 9, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1027 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1027 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1027 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1027 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1027 fzero fzero = refl
orth₃₆ₗ1027 fzero (fsuc fzero) = refl
orth₃₆ₗ1027 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1027 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1027 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1027 = line-bound≡ B₃₆ A₃₆ₗ1027 9 refl

--   叶 1028: 路径 (10, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1028 : Fin 3 → Fin 1
s₃₆ₗ1028 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1029: 路径 (10, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1029 : Fin 3 → Fin 1
s₃₆ₗ1029 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1030: 路径 (10, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1030 : Fin 3 → Fin 1
s₃₆ₗ1030 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1031: 路径 (10, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1031 : Fin 3 → Fin 1
s₃₆ₗ1031 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1032: 路径 (10, 9, 6, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1032 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1032 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1032 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1032 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1032 fzero fzero = refl
orth₃₆ₗ1032 fzero (fsuc fzero) = refl
orth₃₆ₗ1032 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1032 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1032 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1032 = line-bound≡ B₃₆ A₃₆ₗ1032 9 refl

--   叶 1033: 路径 (10, 9, 6, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1033 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1033 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1033 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1033 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1033 fzero fzero = refl
orth₃₆ₗ1033 fzero (fsuc fzero) = refl
orth₃₆ₗ1033 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1033 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1033 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1033 = line-bound≡ B₃₆ A₃₆ₗ1033 9 refl

--   叶 1034: 路径 (10, 9, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1034 : Fin 3 → Fin 1
s₃₆ₗ1034 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1035: 路径 (10, 9, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1035 : Fin 3 → Fin 1
s₃₆ₗ1035 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1036: 路径 (10, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1036 : Fin 3 → Fin 1
s₃₆ₗ1036 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1037: 路径 (10, 9, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1037 : Fin 3 → Fin 1
s₃₆ₗ1037 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1038: 路径 (10, 9, 6, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1038 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1038 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1038 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1038 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1038 fzero fzero = refl
orth₃₆ₗ1038 fzero (fsuc fzero) = refl
orth₃₆ₗ1038 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1038 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1038 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1038 = line-bound≡ B₃₆ A₃₆ₗ1038 9 refl

--   叶 1039: 路径 (10, 9, 6, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1039 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1039 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1039 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1039 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1039 fzero fzero = refl
orth₃₆ₗ1039 fzero (fsuc fzero) = refl
orth₃₆ₗ1039 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1039 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1039 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1039 = line-bound≡ B₃₆ A₃₆ₗ1039 9 refl

--   叶 1040: 路径 (10, 9, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1040 : Fin 2 → Fin 1
s₃₆ₗ1040 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1041: 路径 (10, 9, 6, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1041 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1041 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1041 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1041 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1041 fzero fzero = refl
orth₃₆ₗ1041 fzero (fsuc fzero) = refl
orth₃₆ₗ1041 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1041 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1041 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1041 = line-bound≡ B₃₆ A₃₆ₗ1041 9 refl

--   叶 1042: 路径 (10, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1042 : Fin 2 → Fin 1
s₃₆ₗ1042 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1043: 路径 (10, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1043 : Fin 3 → Fin 1
s₃₆ₗ1043 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1044: 路径 (10, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1044 : Fin 3 → Fin 1
s₃₆ₗ1044 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1045: 路径 (10, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1045 : Fin 3 → Fin 1
s₃₆ₗ1045 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1046: 路径 (10, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1046 : Fin 3 → Fin 1
s₃₆ₗ1046 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1047: 路径 (10, 9, 7, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1047 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1047 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1047 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1047 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1047 fzero fzero = refl
orth₃₆ₗ1047 fzero (fsuc fzero) = refl
orth₃₆ₗ1047 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1047 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1047 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1047 = line-bound≡ B₃₆ A₃₆ₗ1047 9 refl

--   叶 1048: 路径 (10, 9, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1048 : Fin 3 → Fin 1
s₃₆ₗ1048 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1049: 路径 (10, 9, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1049 : Fin 3 → Fin 1
s₃₆ₗ1049 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1050: 路径 (10, 9, 7, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1050 : Fin 3 → Fin 1
s₃₆ₗ1050 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1051: 路径 (10, 9, 7, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1051 : Fin 3 → Fin 1
s₃₆ₗ1051 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1052: 路径 (10, 9, 7, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1052 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1052 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1052 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1052 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1052 fzero fzero = refl
orth₃₆ₗ1052 fzero (fsuc fzero) = refl
orth₃₆ₗ1052 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1052 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1052 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1052 = line-bound≡ B₃₆ A₃₆ₗ1052 9 refl

--   叶 1053: 路径 (10, 9, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1053 : Fin 2 → Fin 1
s₃₆ₗ1053 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1054: 路径 (10, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1054 : Fin 3 → Fin 1
s₃₆ₗ1054 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1055: 路径 (10, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1055 : Fin 3 → Fin 1
s₃₆ₗ1055 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1056: 路径 (10, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1056 : Fin 3 → Fin 1
s₃₆ₗ1056 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1057: 路径 (10, 9, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1057 : Fin 3 → Fin 1
s₃₆ₗ1057 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1058: 路径 (10, 9, 7, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1058 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1058 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1058 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1058 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1058 fzero fzero = refl
orth₃₆ₗ1058 fzero (fsuc fzero) = refl
orth₃₆ₗ1058 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1058 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1058 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1058 = line-bound≡ B₃₆ A₃₆ₗ1058 9 refl

--   叶 1059: 路径 (10, 9, 7, 4, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1059 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1059 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1059 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1059 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1059 fzero fzero = refl
orth₃₆ₗ1059 fzero (fsuc fzero) = refl
orth₃₆ₗ1059 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1059 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1059 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1059 = line-bound≡ B₃₆ A₃₆ₗ1059 9 refl

--   叶 1060: 路径 (10, 9, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1060 : Fin 2 → Fin 1
s₃₆ₗ1060 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1061: 路径 (10, 9, 7, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1061 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1061 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1061 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1061 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1061 fzero fzero = refl
orth₃₆ₗ1061 fzero (fsuc fzero) = refl
orth₃₆ₗ1061 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1061 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1061 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1061 = line-bound≡ B₃₆ A₃₆ₗ1061 9 refl

--   叶 1062: 路径 (10, 9, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1062 : Fin 3 → Fin 1
s₃₆ₗ1062 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1063: 路径 (10, 9, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1063 : Fin 3 → Fin 1
s₃₆ₗ1063 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1064: 路径 (10, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1064 : Fin 3 → Fin 1
s₃₆ₗ1064 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1065: 路径 (10, 9, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1065 : Fin 3 → Fin 1
s₃₆ₗ1065 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1066: 路径 (10, 9, 7, 6, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1066 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1066 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1066 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1066 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1066 fzero fzero = refl
orth₃₆ₗ1066 fzero (fsuc fzero) = refl
orth₃₆ₗ1066 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1066 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1066 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1066 = line-bound≡ B₃₆ A₃₆ₗ1066 9 refl

--   叶 1067: 路径 (10, 9, 7, 6, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1067 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1067 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1067 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1067 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1067 fzero fzero = refl
orth₃₆ₗ1067 fzero (fsuc fzero) = refl
orth₃₆ₗ1067 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1067 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1067 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1067 = line-bound≡ B₃₆ A₃₆ₗ1067 9 refl

--   叶 1068: 路径 (10, 9, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1068 : Fin 3 → Fin 1
s₃₆ₗ1068 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1069: 路径 (10, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1069 : Fin 3 → Fin 1
s₃₆ₗ1069 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1070: 路径 (10, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1070 : Fin 3 → Fin 1
s₃₆ₗ1070 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1071: 路径 (10, 9, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1071 : Fin 3 → Fin 1
s₃₆ₗ1071 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1072: 路径 (10, 9, 7, 6, 4, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1072 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1072 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1072 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1072 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1072 fzero fzero = refl
orth₃₆ₗ1072 fzero (fsuc fzero) = refl
orth₃₆ₗ1072 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1072 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1072 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1072 = line-bound≡ B₃₆ A₃₆ₗ1072 9 refl

--   叶 1073: 路径 (10, 9, 7, 6, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1073 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1073 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1073 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1073 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1073 fzero fzero = refl
orth₃₆ₗ1073 fzero (fsuc fzero) = refl
orth₃₆ₗ1073 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1073 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1073 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1073 = line-bound≡ B₃₆ A₃₆ₗ1073 9 refl

--   叶 1074: 路径 (10, 9, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1074 : Fin 2 → Fin 1
s₃₆ₗ1074 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1075: 路径 (10, 9, 7, 6, 5), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1075 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1075 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1075 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1075 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1075 fzero fzero = refl
orth₃₆ₗ1075 fzero (fsuc fzero) = refl
orth₃₆ₗ1075 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1075 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1075 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1075 = line-bound≡ B₃₆ A₃₆ₗ1075 9 refl

--   叶 1076: 路径 (10, 9, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1076 : Fin 2 → Fin 1
s₃₆ₗ1076 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1077: 路径 (10, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1077 : Fin 2 → Fin 1
s₃₆ₗ1077 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1078: 路径 (10, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1078 : Fin 3 → Fin 1
s₃₆ₗ1078 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1079: 路径 (10, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1079 : Fin 3 → Fin 1
s₃₆ₗ1079 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1080: 路径 (10, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1080 : Fin 3 → Fin 1
s₃₆ₗ1080 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1081: 路径 (10, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1081 : Fin 3 → Fin 1
s₃₆ₗ1081 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1082: 路径 (10, 9, 8, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1082 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1082 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1082 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1082 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1082 fzero fzero = refl
orth₃₆ₗ1082 fzero (fsuc fzero) = refl
orth₃₆ₗ1082 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1082 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1082 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1082 = line-bound≡ B₃₆ A₃₆ₗ1082 9 refl

--   叶 1083: 路径 (10, 9, 8, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1083 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1083 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1083 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1083 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1083 fzero fzero = refl
orth₃₆ₗ1083 fzero (fsuc fzero) = refl
orth₃₆ₗ1083 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1083 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1083 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1083 = line-bound≡ B₃₆ A₃₆ₗ1083 9 refl

--   叶 1084: 路径 (10, 9, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1084 : Fin 3 → Fin 1
s₃₆ₗ1084 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1085: 路径 (10, 9, 8, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1085 : Fin 3 → Fin 1
s₃₆ₗ1085 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1086: 路径 (10, 9, 8, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1086 : Fin 3 → Fin 1
s₃₆ₗ1086 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1087: 路径 (10, 9, 8, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1087 : Fin 3 → Fin 1
s₃₆ₗ1087 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1088: 路径 (10, 9, 8, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1088 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1088 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1088 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1088 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1088 fzero fzero = refl
orth₃₆ₗ1088 fzero (fsuc fzero) = refl
orth₃₆ₗ1088 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1088 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1088 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1088 = line-bound≡ B₃₆ A₃₆ₗ1088 9 refl

--   叶 1089: 路径 (10, 9, 8, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1089 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1089 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1089 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1089 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1089 fzero fzero = refl
orth₃₆ₗ1089 fzero (fsuc fzero) = refl
orth₃₆ₗ1089 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1089 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1089 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1089 = line-bound≡ B₃₆ A₃₆ₗ1089 9 refl

--   叶 1090: 路径 (10, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1090 : Fin 2 → Fin 1
s₃₆ₗ1090 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1091: 路径 (10, 9, 8, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1091 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1091 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1091 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1091 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1091 fzero fzero = refl
orth₃₆ₗ1091 fzero (fsuc fzero) = refl
orth₃₆ₗ1091 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1091 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1091 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1091 = line-bound≡ B₃₆ A₃₆ₗ1091 9 refl

--   叶 1092: 路径 (10, 9, 8, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1092 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1092 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1092 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1092 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1092 fzero fzero = refl
orth₃₆ₗ1092 fzero (fsuc fzero) = refl
orth₃₆ₗ1092 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1092 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1092 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1092 = line-bound≡ B₃₆ A₃₆ₗ1092 9 refl

--   叶 1093: 路径 (10, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1093 : Fin 3 → Fin 1
s₃₆ₗ1093 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1094: 路径 (10, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1094 : Fin 3 → Fin 1
s₃₆ₗ1094 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1095: 路径 (10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1095 : Fin 3 → Fin 1
s₃₆ₗ1095 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1096: 路径 (10, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1096 : Fin 3 → Fin 1
s₃₆ₗ1096 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1097: 路径 (10, 9, 8, 7, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1097 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1097 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1097 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1097 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1097 fzero fzero = refl
orth₃₆ₗ1097 fzero (fsuc fzero) = refl
orth₃₆ₗ1097 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1097 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1097 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1097 = line-bound≡ B₃₆ A₃₆ₗ1097 9 refl

--   叶 1098: 路径 (10, 9, 8, 7, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1098 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1098 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1098 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1098 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1098 fzero fzero = refl
orth₃₆ₗ1098 fzero (fsuc fzero) = refl
orth₃₆ₗ1098 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1098 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1098 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1098 = line-bound≡ B₃₆ A₃₆ₗ1098 9 refl

--   叶 1099: 路径 (10, 9, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1099 : Fin 3 → Fin 1
s₃₆ₗ1099 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1100: 路径 (10, 9, 8, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1100 : Fin 3 → Fin 1
s₃₆ₗ1100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1101: 路径 (10, 9, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1101 : Fin 3 → Fin 1
s₃₆ₗ1101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1102: 路径 (10, 9, 8, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1102 : Fin 3 → Fin 1
s₃₆ₗ1102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1103: 路径 (10, 9, 8, 7, 4, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1103 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1103 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1103 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1103 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1103 fzero fzero = refl
orth₃₆ₗ1103 fzero (fsuc fzero) = refl
orth₃₆ₗ1103 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1103 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1103 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1103 = line-bound≡ B₃₆ A₃₆ₗ1103 9 refl

--   叶 1104: 路径 (10, 9, 8, 7, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1104 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1104 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1104 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1104 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1104 fzero fzero = refl
orth₃₆ₗ1104 fzero (fsuc fzero) = refl
orth₃₆ₗ1104 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1104 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1104 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1104 = line-bound≡ B₃₆ A₃₆ₗ1104 9 refl

--   叶 1105: 路径 (10, 9, 8, 7, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1105 : Fin 2 → Fin 1
s₃₆ₗ1105 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1106: 路径 (10, 9, 8, 7, 5), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1106 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1106 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1106 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1106 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1106 fzero fzero = refl
orth₃₆ₗ1106 fzero (fsuc fzero) = refl
orth₃₆ₗ1106 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1106 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1106 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1106 = line-bound≡ B₃₆ A₃₆ₗ1106 9 refl

--   叶 1107: 路径 (10, 9, 8, 7, 6), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1107 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1107 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1107 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1107 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1107 fzero fzero = refl
orth₃₆ₗ1107 fzero (fsuc fzero) = refl
orth₃₆ₗ1107 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1107 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1107 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1107 = line-bound≡ B₃₆ A₃₆ₗ1107 9 refl

--   叶 1108: 路径 (10, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1108 : Fin 2 → Fin 1
s₃₆ₗ1108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1109: 路径 (10, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1109 : Fin 2 → Fin 1
s₃₆ₗ1109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1110: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1110 : Fin 2 → Fin 1
s₃₆ₗ1110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1111: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₆ₗ1111 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₆ₚ10 c k) ⊗ (ω₃₆ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1111 fzero fzero = refl
orth₃₆ₗ1111 fzero (fsuc fzero) = refl
orth₃₆ₗ1111 (fsuc fzero) fzero = refl
orth₃₆ₗ1111 (fsuc fzero) (fsuc fzero) = refl

sub₃₆k₁t₀ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))
sub₃₆k₁t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₃₆ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₆ₗ1111 10 hyp₃₆ₚ10 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1107 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1107 9 hyp₃₆ₗ1107 ≤-refl
              , leaf 1 3 A₃₆ₗ1106 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1106 9 hyp₃₆ₗ1106 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1105 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1104 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1104 9 hyp₃₆ₗ1104 ≤-refl
                 , leaf 1 3 A₃₆ₗ1103 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1103 9 hyp₃₆ₗ1103 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1099 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1098 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1098 9 hyp₃₆ₗ1098 ≤-refl
              , leaf 1 3 A₃₆ₗ1097 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1097 9 hyp₃₆ₗ1097 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1096 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1095 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1094 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1093 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1092 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1092 9 hyp₃₆ₗ1092 ≤-refl
           , leaf 1 3 A₃₆ₗ1091 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1091 9 hyp₃₆ₗ1091 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1090 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1089 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1089 9 hyp₃₆ₗ1089 ≤-refl
              , leaf 1 3 A₃₆ₗ1088 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1088 9 hyp₃₆ₗ1088 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1087 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1086 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1085 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1084 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1083 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1083 9 hyp₃₆ₗ1083 ≤-refl
           , leaf 1 3 A₃₆ₗ1082 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1082 9 hyp₃₆ₗ1082 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1081 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1080 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1079 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1078 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1077 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1076 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1075 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1075 9 hyp₃₆ₗ1075 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1074 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1073 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1073 9 hyp₃₆ₗ1073 ≤-refl
                 , leaf 1 3 A₃₆ₗ1072 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1072 9 hyp₃₆ₗ1072 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1071 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1070 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1069 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1068 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1067 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1067 9 hyp₃₆ₗ1067 ≤-refl
              , leaf 1 3 A₃₆ₗ1066 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1066 9 hyp₃₆ₗ1066 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1065 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1064 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1063 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1062 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1061 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1061 9 hyp₃₆ₗ1061 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1060 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1059 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1059 9 hyp₃₆ₗ1059 ≤-refl
              , leaf 1 3 A₃₆ₗ1058 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1058 9 hyp₃₆ₗ1058 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1057 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1056 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1055 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1054 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1053 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1052 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1052 9 hyp₃₆ₗ1052 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1051 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1050 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1049 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1048 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1047 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1047 9 hyp₃₆ₗ1047 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1046 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1045 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1044 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1043 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1042 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1041 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1041 9 hyp₃₆ₗ1041 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1040 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1039 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1039 9 hyp₃₆ₗ1039 ≤-refl
              , leaf 1 3 A₃₆ₗ1038 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1038 9 hyp₃₆ₗ1038 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1037 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1036 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1035 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1034 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1033 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1033 9 hyp₃₆ₗ1033 ≤-refl
           , leaf 1 3 A₃₆ₗ1032 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1032 9 hyp₃₆ₗ1032 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1031 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1030 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1029 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1028 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1027 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1027 9 hyp₃₆ₗ1027 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1026 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1025 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1025 9 hyp₃₆ₗ1025 ≤-refl
           , leaf 1 3 A₃₆ₗ1024 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1024 9 hyp₃₆ₗ1024 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1023 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1022 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1021 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1020 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1019 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1018 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1018 9 hyp₃₆ₗ1018 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1017 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1016 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1015 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1014 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1013 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1013 9 hyp₃₆ₗ1013 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1012 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1011 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1010 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1009 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1008 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1007 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1006 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1006 9 hyp₃₆ₗ1006 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1005 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1004 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1003 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1003 9 hyp₃₆ₗ1003 ≤-refl
                 , leaf 1 3 A₃₆ₗ1002 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1002 9 hyp₃₆ₗ1002 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1001 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1000 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ999 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ998 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ997 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ997 9 hyp₃₆ₗ997 ≤-refl
              , leaf 1 3 A₃₆ₗ996 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ996 9 hyp₃₆ₗ996 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ995 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ994 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ993 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ992 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ991 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ990 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ990 9 hyp₃₆ₗ990 ≤-refl
              , leaf 1 3 A₃₆ₗ989 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ989 9 hyp₃₆ₗ989 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ988 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ987 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ986 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ985 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ984 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ984 9 hyp₃₆ₗ984 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ983 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ982 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ981 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ980 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ979 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ978 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ977 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ976 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ975 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ974 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ974 9 hyp₃₆ₗ974 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ973 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ972 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ971 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ971 9 hyp₃₆ₗ971 ≤-refl
              , leaf 1 3 A₃₆ₗ970 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ970 9 hyp₃₆ₗ970 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ969 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ968 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ967 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ966 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ965 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ965 9 hyp₃₆ₗ965 ≤-refl
           , leaf 1 3 A₃₆ₗ964 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ964 9 hyp₃₆ₗ964 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ963 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ962 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ961 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ960 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ959 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ958 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ958 9 hyp₃₆ₗ958 ≤-refl
           , leaf 1 3 A₃₆ₗ957 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ957 9 hyp₃₆ₗ957 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ956 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ955 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ954 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ953 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ952 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ952 9 hyp₃₆ₗ952 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ951 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ950 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ949 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ948 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ947 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ946 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ945 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ944 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ943 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ942 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ941 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ940 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ939 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ938 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ938 9 hyp₃₆ₗ938 ≤-refl
                 , leaf 1 3 A₃₆ₗ937 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ937 9 hyp₃₆ₗ937 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ936 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ935 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ934 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ933 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ932 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ932 9 hyp₃₆ₗ932 ≤-refl
              , leaf 1 3 A₃₆ₗ931 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ931 9 hyp₃₆ₗ931 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ930 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ929 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ928 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ927 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ926 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ925 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ925 9 hyp₃₆ₗ925 ≤-refl
              , leaf 1 3 A₃₆ₗ924 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ924 9 hyp₃₆ₗ924 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ923 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ922 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ921 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ920 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ919 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ919 9 hyp₃₆ₗ919 ≤-refl
           , leaf 1 3 A₃₆ₗ918 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ918 9 hyp₃₆ₗ918 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ917 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ916 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ915 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ914 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ913 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ912 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ911 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ911 9 hyp₃₆ₗ911 ≤-refl
              , leaf 1 3 A₃₆ₗ910 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ910 9 hyp₃₆ₗ910 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ909 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ908 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ907 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ906 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ905 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ905 9 hyp₃₆ₗ905 ≤-refl
           , leaf 1 3 A₃₆ₗ904 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ904 9 hyp₃₆ₗ904 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ903 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ902 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ901 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ900 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ899 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ898 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ897 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ896 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ895 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ894 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ893 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ892 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ891 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ890 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ889 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ888 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ887 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ886 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ885 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ884 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ883 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ882 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ881 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ880 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ879 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ878 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ877 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ876 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ875 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ874 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ873 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ872 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ871 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ870 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ869 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ868 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ867 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ866 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ865 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ864 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ863 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ862 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ861 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ860 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ859 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ858 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ857 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ857 9 hyp₃₆ₗ857 ≤-refl
              , leaf 1 3 A₃₆ₗ856 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ856 9 hyp₃₆ₗ856 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ855 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ854 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ853 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ852 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ851 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ851 9 hyp₃₆ₗ851 ≤-refl
           , leaf 1 3 A₃₆ₗ850 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ850 9 hyp₃₆ₗ850 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ849 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ848 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ847 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ846 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ845 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ844 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ844 9 hyp₃₆ₗ844 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ843 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ842 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ841 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ840 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ839 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ838 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ837 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ836 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ835 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ834 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ834 9 hyp₃₆ₗ834 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ833 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ832 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ831 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ830 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ829 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ828 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ827 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ826 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ825 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ824 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ823 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ822 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ821 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ821 9 hyp₃₆ₗ821 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ820 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ819 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ818 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ817 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ816 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ816 9 hyp₃₆ₗ816 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ815 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ814 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ813 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ812 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ811 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ810 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ810 9 hyp₃₆ₗ810 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ809 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ808 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ807 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ806 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ805 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ805 9 hyp₃₆ₗ805 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ804 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ803 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ802 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ801 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ800 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ799 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ798 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ797 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ796 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ795 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ794 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ793 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ792 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ791 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ790 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ789 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ788 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ787 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ786 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ785 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ784 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ783 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ782 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ781 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ780 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ779 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ778 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ777 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ776 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ775 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ774 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ773 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ772 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ771 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ770 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ769 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ768 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ767 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ766 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ765 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ764 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ763 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ762 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 1: 路径 (11), 578 片叶子
--   叶 1112: 路径 (11, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1112 : Fin 3 → Fin 1
s₃₆ₗ1112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1113: 路径 (11, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1113 : Fin 3 → Fin 1
s₃₆ₗ1113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1114: 路径 (11, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1114 : Fin 3 → Fin 1
s₃₆ₗ1114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1115: 路径 (11, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1115 : Fin 3 → Fin 1
s₃₆ₗ1115 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1116: 路径 (11, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1116 : Fin 3 → Fin 1
s₃₆ₗ1116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1117: 路径 (11, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1117 : Fin 3 → Fin 1
s₃₆ₗ1117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1118: 路径 (11, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1118 : Fin 3 → Fin 1
s₃₆ₗ1118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1119: 路径 (11, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1119 : Fin 3 → Fin 1
s₃₆ₗ1119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1120: 路径 (11, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1120 : Fin 2 → Fin 1
s₃₆ₗ1120 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1121: 路径 (11, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1121 : Fin 3 → Fin 1
s₃₆ₗ1121 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1122: 路径 (11, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1122 : Fin 3 → Fin 1
s₃₆ₗ1122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1123: 路径 (11, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1123 : Fin 3 → Fin 1
s₃₆ₗ1123 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1124: 路径 (11, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1124 : Fin 3 → Fin 1
s₃₆ₗ1124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1125: 路径 (11, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1125 : Fin 3 → Fin 1
s₃₆ₗ1125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1126: 路径 (11, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1126 : Fin 3 → Fin 1
s₃₆ₗ1126 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1127: 路径 (11, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1127 : Fin 3 → Fin 1
s₃₆ₗ1127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1128: 路径 (11, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1128 : Fin 3 → Fin 1
s₃₆ₗ1128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1129: 路径 (11, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1129 : Fin 2 → Fin 1
s₃₆ₗ1129 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1130: 路径 (11, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1130 : Fin 2 → Fin 1
s₃₆ₗ1130 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1131: 路径 (11, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1131 : Fin 3 → Fin 1
s₃₆ₗ1131 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1132: 路径 (11, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1132 : Fin 3 → Fin 1
s₃₆ₗ1132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1133: 路径 (11, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1133 : Fin 3 → Fin 1
s₃₆ₗ1133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1134: 路径 (11, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1134 : Fin 3 → Fin 1
s₃₆ₗ1134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1135: 路径 (11, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1135 : Fin 3 → Fin 1
s₃₆ₗ1135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1136: 路径 (11, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1136 : Fin 3 → Fin 1
s₃₆ₗ1136 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1137: 路径 (11, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1137 : Fin 3 → Fin 1
s₃₆ₗ1137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1138: 路径 (11, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1138 : Fin 3 → Fin 1
s₃₆ₗ1138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1139: 路径 (11, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1139 : Fin 2 → Fin 1
s₃₆ₗ1139 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1140: 路径 (11, 4, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1140 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1140 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1140 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1140 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1140 fzero fzero = refl
orth₃₆ₗ1140 fzero (fsuc fzero) = refl
orth₃₆ₗ1140 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1140 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1140 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1140 = line-bound≡ B₃₆ A₃₆ₗ1140 9 refl

--   叶 1141: 路径 (11, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1141 : Fin 2 → Fin 1
s₃₆ₗ1141 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1142: 路径 (11, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1142 : Fin 3 → Fin 1
s₃₆ₗ1142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1143: 路径 (11, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1143 : Fin 3 → Fin 1
s₃₆ₗ1143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1144: 路径 (11, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1144 : Fin 3 → Fin 1
s₃₆ₗ1144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1145: 路径 (11, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1145 : Fin 3 → Fin 1
s₃₆ₗ1145 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1146: 路径 (11, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1146 : Fin 3 → Fin 1
s₃₆ₗ1146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1147: 路径 (11, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1147 : Fin 3 → Fin 1
s₃₆ₗ1147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1148: 路径 (11, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1148 : Fin 3 → Fin 1
s₃₆ₗ1148 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1149: 路径 (11, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1149 : Fin 3 → Fin 1
s₃₆ₗ1149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1150: 路径 (11, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1150 : Fin 2 → Fin 1
s₃₆ₗ1150 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1151: 路径 (11, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1151 : Fin 3 → Fin 1
s₃₆ₗ1151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1152: 路径 (11, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1152 : Fin 3 → Fin 1
s₃₆ₗ1152 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1153: 路径 (11, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1153 : Fin 3 → Fin 1
s₃₆ₗ1153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1154: 路径 (11, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1154 : Fin 3 → Fin 1
s₃₆ₗ1154 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1155: 路径 (11, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1155 : Fin 3 → Fin 1
s₃₆ₗ1155 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1156: 路径 (11, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1156 : Fin 3 → Fin 1
s₃₆ₗ1156 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1157: 路径 (11, 5, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1157 : Fin 3 → Fin 1
s₃₆ₗ1157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1158: 路径 (11, 5, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1158 : Fin 3 → Fin 1
s₃₆ₗ1158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1159: 路径 (11, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1159 : Fin 2 → Fin 1
s₃₆ₗ1159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1160: 路径 (11, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1160 : Fin 2 → Fin 1
s₃₆ₗ1160 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1161: 路径 (11, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1161 : Fin 3 → Fin 1
s₃₆ₗ1161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1162: 路径 (11, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1162 : Fin 3 → Fin 1
s₃₆ₗ1162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1163: 路径 (11, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1163 : Fin 3 → Fin 1
s₃₆ₗ1163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1164: 路径 (11, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1164 : Fin 3 → Fin 1
s₃₆ₗ1164 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1165: 路径 (11, 5, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1165 : Fin 3 → Fin 1
s₃₆ₗ1165 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1166: 路径 (11, 5, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1166 : Fin 3 → Fin 1
s₃₆ₗ1166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1167: 路径 (11, 5, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1167 : Fin 3 → Fin 1
s₃₆ₗ1167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1168: 路径 (11, 5, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1168 : Fin 3 → Fin 1
s₃₆ₗ1168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1169: 路径 (11, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1169 : Fin 2 → Fin 1
s₃₆ₗ1169 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1170: 路径 (11, 5, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1170 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1170 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1170 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1170 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1170 fzero fzero = refl
orth₃₆ₗ1170 fzero (fsuc fzero) = refl
orth₃₆ₗ1170 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1170 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1170 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1170 = line-bound≡ B₃₆ A₃₆ₗ1170 9 refl

--   叶 1171: 路径 (11, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1171 : Fin 2 → Fin 1
s₃₆ₗ1171 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1172: 路径 (11, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1172 : Fin 2 → Fin 1
s₃₆ₗ1172 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1173: 路径 (11, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1173 : Fin 3 → Fin 1
s₃₆ₗ1173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1174: 路径 (11, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1174 : Fin 3 → Fin 1
s₃₆ₗ1174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1175: 路径 (11, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1175 : Fin 3 → Fin 1
s₃₆ₗ1175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1176: 路径 (11, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1176 : Fin 3 → Fin 1
s₃₆ₗ1176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1177: 路径 (11, 6, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1177 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1177 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1177 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1177 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1177 fzero fzero = refl
orth₃₆ₗ1177 fzero (fsuc fzero) = refl
orth₃₆ₗ1177 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1177 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1177 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1177 = line-bound≡ B₃₆ A₃₆ₗ1177 9 refl

--   叶 1178: 路径 (11, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1178 : Fin 3 → Fin 1
s₃₆ₗ1178 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1179: 路径 (11, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1179 : Fin 3 → Fin 1
s₃₆ₗ1179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1180: 路径 (11, 6, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1180 : Fin 3 → Fin 1
s₃₆ₗ1180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1181: 路径 (11, 6, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1181 : Fin 3 → Fin 1
s₃₆ₗ1181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1182: 路径 (11, 6, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1182 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1182 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1182 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1182 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1182 fzero fzero = refl
orth₃₆ₗ1182 fzero (fsuc fzero) = refl
orth₃₆ₗ1182 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1182 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1182 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1182 = line-bound≡ B₃₆ A₃₆ₗ1182 9 refl

--   叶 1183: 路径 (11, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1183 : Fin 2 → Fin 1
s₃₆ₗ1183 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1184: 路径 (11, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1184 : Fin 3 → Fin 1
s₃₆ₗ1184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1185: 路径 (11, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1185 : Fin 3 → Fin 1
s₃₆ₗ1185 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1186: 路径 (11, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1186 : Fin 3 → Fin 1
s₃₆ₗ1186 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1187: 路径 (11, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1187 : Fin 3 → Fin 1
s₃₆ₗ1187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1188: 路径 (11, 6, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1188 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1188 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1188 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1188 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1188 fzero fzero = refl
orth₃₆ₗ1188 fzero (fsuc fzero) = refl
orth₃₆ₗ1188 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1188 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1188 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1188 = line-bound≡ B₃₆ A₃₆ₗ1188 9 refl

--   叶 1189: 路径 (11, 6, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1189 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1189 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1189 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1189 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1189 fzero fzero = refl
orth₃₆ₗ1189 fzero (fsuc fzero) = refl
orth₃₆ₗ1189 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1189 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1189 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1189 = line-bound≡ B₃₆ A₃₆ₗ1189 9 refl

--   叶 1190: 路径 (11, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1190 : Fin 2 → Fin 1
s₃₆ₗ1190 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1191: 路径 (11, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1191 : Fin 3 → Fin 1
s₃₆ₗ1191 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1192: 路径 (11, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1192 : Fin 3 → Fin 1
s₃₆ₗ1192 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1193: 路径 (11, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1193 : Fin 3 → Fin 1
s₃₆ₗ1193 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1194: 路径 (11, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1194 : Fin 3 → Fin 1
s₃₆ₗ1194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1195: 路径 (11, 6, 5, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1195 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1195 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1195 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1195 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1195 fzero fzero = refl
orth₃₆ₗ1195 fzero (fsuc fzero) = refl
orth₃₆ₗ1195 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1195 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1195 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1195 = line-bound≡ B₃₆ A₃₆ₗ1195 9 refl

--   叶 1196: 路径 (11, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1196 : Fin 3 → Fin 1
s₃₆ₗ1196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1197: 路径 (11, 6, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1197 : Fin 3 → Fin 1
s₃₆ₗ1197 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1198: 路径 (11, 6, 5, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1198 : Fin 3 → Fin 1
s₃₆ₗ1198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1199: 路径 (11, 6, 5, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1199 : Fin 3 → Fin 1
s₃₆ₗ1199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1200: 路径 (11, 6, 5, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1200 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1200 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1200 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1200 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1200 fzero fzero = refl
orth₃₆ₗ1200 fzero (fsuc fzero) = refl
orth₃₆ₗ1200 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1200 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1200 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1200 = line-bound≡ B₃₆ A₃₆ₗ1200 9 refl

--   叶 1201: 路径 (11, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1201 : Fin 2 → Fin 1
s₃₆ₗ1201 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1202: 路径 (11, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1202 : Fin 3 → Fin 1
s₃₆ₗ1202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1203: 路径 (11, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1203 : Fin 3 → Fin 1
s₃₆ₗ1203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1204: 路径 (11, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1204 : Fin 3 → Fin 1
s₃₆ₗ1204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1205: 路径 (11, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1205 : Fin 3 → Fin 1
s₃₆ₗ1205 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1206: 路径 (11, 6, 5, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1206 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1206 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1206 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1206 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1206 fzero fzero = refl
orth₃₆ₗ1206 fzero (fsuc fzero) = refl
orth₃₆ₗ1206 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1206 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1206 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1206 = line-bound≡ B₃₆ A₃₆ₗ1206 9 refl

--   叶 1207: 路径 (11, 6, 5, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1207 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1207 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1207 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1207 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1207 fzero fzero = refl
orth₃₆ₗ1207 fzero (fsuc fzero) = refl
orth₃₆ₗ1207 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1207 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1207 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1207 = line-bound≡ B₃₆ A₃₆ₗ1207 9 refl

--   叶 1208: 路径 (11, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1208 : Fin 2 → Fin 1
s₃₆ₗ1208 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1209: 路径 (11, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1209 : Fin 2 → Fin 1
s₃₆ₗ1209 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1210: 路径 (11, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1210 : Fin 2 → Fin 1
s₃₆ₗ1210 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1211: 路径 (11, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1211 : Fin 3 → Fin 1
s₃₆ₗ1211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1212: 路径 (11, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1212 : Fin 3 → Fin 1
s₃₆ₗ1212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1213: 路径 (11, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1213 : Fin 3 → Fin 1
s₃₆ₗ1213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1214: 路径 (11, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1214 : Fin 3 → Fin 1
s₃₆ₗ1214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1215: 路径 (11, 7, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1215 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1215 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1215 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1215 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1215 fzero fzero = refl
orth₃₆ₗ1215 fzero (fsuc fzero) = refl
orth₃₆ₗ1215 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1215 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1215 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1215 = line-bound≡ B₃₆ A₃₆ₗ1215 9 refl

--   叶 1216: 路径 (11, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1216 : Fin 3 → Fin 1
s₃₆ₗ1216 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1217: 路径 (11, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1217 : Fin 3 → Fin 1
s₃₆ₗ1217 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1218: 路径 (11, 7, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1218 : Fin 3 → Fin 1
s₃₆ₗ1218 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1219: 路径 (11, 7, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1219 : Fin 3 → Fin 1
s₃₆ₗ1219 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1220: 路径 (11, 7, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1220 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1220 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1220 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1220 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1220 fzero fzero = refl
orth₃₆ₗ1220 fzero (fsuc fzero) = refl
orth₃₆ₗ1220 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1220 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1220 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1220 = line-bound≡ B₃₆ A₃₆ₗ1220 9 refl

--   叶 1221: 路径 (11, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1221 : Fin 2 → Fin 1
s₃₆ₗ1221 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1222: 路径 (11, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1222 : Fin 3 → Fin 1
s₃₆ₗ1222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1223: 路径 (11, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1223 : Fin 3 → Fin 1
s₃₆ₗ1223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1224: 路径 (11, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1224 : Fin 3 → Fin 1
s₃₆ₗ1224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1225: 路径 (11, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1225 : Fin 3 → Fin 1
s₃₆ₗ1225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1226: 路径 (11, 7, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1226 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1226 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1226 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1226 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1226 fzero fzero = refl
orth₃₆ₗ1226 fzero (fsuc fzero) = refl
orth₃₆ₗ1226 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1226 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1226 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1226 = line-bound≡ B₃₆ A₃₆ₗ1226 9 refl

--   叶 1227: 路径 (11, 7, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1227 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1227 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1227 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1227 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1227 fzero fzero = refl
orth₃₆ₗ1227 fzero (fsuc fzero) = refl
orth₃₆ₗ1227 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1227 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1227 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1227 = line-bound≡ B₃₆ A₃₆ₗ1227 9 refl

--   叶 1228: 路径 (11, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1228 : Fin 2 → Fin 1
s₃₆ₗ1228 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1229: 路径 (11, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1229 : Fin 3 → Fin 1
s₃₆ₗ1229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1230: 路径 (11, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1230 : Fin 3 → Fin 1
s₃₆ₗ1230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1231: 路径 (11, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1231 : Fin 3 → Fin 1
s₃₆ₗ1231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1232: 路径 (11, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1232 : Fin 3 → Fin 1
s₃₆ₗ1232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1233: 路径 (11, 7, 5, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1233 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1233 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1233 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1233 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1233 fzero fzero = refl
orth₃₆ₗ1233 fzero (fsuc fzero) = refl
orth₃₆ₗ1233 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1233 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1233 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1233 = line-bound≡ B₃₆ A₃₆ₗ1233 9 refl

--   叶 1234: 路径 (11, 7, 5, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1234 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1234 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1234 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1234 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1234 fzero fzero = refl
orth₃₆ₗ1234 fzero (fsuc fzero) = refl
orth₃₆ₗ1234 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1234 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1234 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1234 = line-bound≡ B₃₆ A₃₆ₗ1234 9 refl

--   叶 1235: 路径 (11, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1235 : Fin 3 → Fin 1
s₃₆ₗ1235 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1236: 路径 (11, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1236 : Fin 3 → Fin 1
s₃₆ₗ1236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1237: 路径 (11, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1237 : Fin 3 → Fin 1
s₃₆ₗ1237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1238: 路径 (11, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1238 : Fin 3 → Fin 1
s₃₆ₗ1238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1239: 路径 (11, 7, 5, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1239 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1239 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1239 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1239 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1239 fzero fzero = refl
orth₃₆ₗ1239 fzero (fsuc fzero) = refl
orth₃₆ₗ1239 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1239 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1239 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1239 = line-bound≡ B₃₆ A₃₆ₗ1239 9 refl

--   叶 1240: 路径 (11, 7, 5, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1240 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1240 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1240 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1240 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1240 fzero fzero = refl
orth₃₆ₗ1240 fzero (fsuc fzero) = refl
orth₃₆ₗ1240 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1240 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1240 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1240 = line-bound≡ B₃₆ A₃₆ₗ1240 9 refl

--   叶 1241: 路径 (11, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1241 : Fin 2 → Fin 1
s₃₆ₗ1241 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1242: 路径 (11, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1242 : Fin 2 → Fin 1
s₃₆ₗ1242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1243: 路径 (11, 7, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1243 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1243 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1243 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1243 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1243 fzero fzero = refl
orth₃₆ₗ1243 fzero (fsuc fzero) = refl
orth₃₆ₗ1243 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1243 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1243 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1243 = line-bound≡ B₃₆ A₃₆ₗ1243 9 refl

--   叶 1244: 路径 (11, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1244 : Fin 2 → Fin 1
s₃₆ₗ1244 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1245: 路径 (11, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1245 : Fin 3 → Fin 1
s₃₆ₗ1245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1246: 路径 (11, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1246 : Fin 3 → Fin 1
s₃₆ₗ1246 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1247: 路径 (11, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1247 : Fin 3 → Fin 1
s₃₆ₗ1247 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1248: 路径 (11, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1248 : Fin 3 → Fin 1
s₃₆ₗ1248 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1249: 路径 (11, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1249 : Fin 3 → Fin 1
s₃₆ₗ1249 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1250: 路径 (11, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1250 : Fin 3 → Fin 1
s₃₆ₗ1250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1251: 路径 (11, 8, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1251 : Fin 3 → Fin 1
s₃₆ₗ1251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1252: 路径 (11, 8, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1252 : Fin 3 → Fin 1
s₃₆ₗ1252 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1253: 路径 (11, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1253 : Fin 2 → Fin 1
s₃₆ₗ1253 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1254: 路径 (11, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1254 : Fin 3 → Fin 1
s₃₆ₗ1254 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1255: 路径 (11, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1255 : Fin 3 → Fin 1
s₃₆ₗ1255 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1256: 路径 (11, 8, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1256 : Fin 3 → Fin 1
s₃₆ₗ1256 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1257: 路径 (11, 8, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1257 : Fin 3 → Fin 1
s₃₆ₗ1257 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1258: 路径 (11, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1258 : Fin 3 → Fin 1
s₃₆ₗ1258 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1259: 路径 (11, 8, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1259 : Fin 3 → Fin 1
s₃₆ₗ1259 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1260: 路径 (11, 8, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1260 : Fin 3 → Fin 1
s₃₆ₗ1260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1261: 路径 (11, 8, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1261 : Fin 3 → Fin 1
s₃₆ₗ1261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1262: 路径 (11, 8, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1262 : Fin 2 → Fin 1
s₃₆ₗ1262 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1263: 路径 (11, 8, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1263 : Fin 2 → Fin 1
s₃₆ₗ1263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1264: 路径 (11, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1264 : Fin 3 → Fin 1
s₃₆ₗ1264 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1265: 路径 (11, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1265 : Fin 3 → Fin 1
s₃₆ₗ1265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1266: 路径 (11, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1266 : Fin 3 → Fin 1
s₃₆ₗ1266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1267: 路径 (11, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1267 : Fin 3 → Fin 1
s₃₆ₗ1267 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1268: 路径 (11, 8, 4, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1268 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1268 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1268 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1268 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1268 fzero fzero = refl
orth₃₆ₗ1268 fzero (fsuc fzero) = refl
orth₃₆ₗ1268 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1268 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1268 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1268 = line-bound≡ B₃₆ A₃₆ₗ1268 9 refl

--   叶 1269: 路径 (11, 8, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1269 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1269 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1269 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1269 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1269 fzero fzero = refl
orth₃₆ₗ1269 fzero (fsuc fzero) = refl
orth₃₆ₗ1269 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1269 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1269 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1269 = line-bound≡ B₃₆ A₃₆ₗ1269 9 refl

--   叶 1270: 路径 (11, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1270 : Fin 2 → Fin 1
s₃₆ₗ1270 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1271: 路径 (11, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1271 : Fin 3 → Fin 1
s₃₆ₗ1271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1272: 路径 (11, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1272 : Fin 3 → Fin 1
s₃₆ₗ1272 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1273: 路径 (11, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1273 : Fin 3 → Fin 1
s₃₆ₗ1273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1274: 路径 (11, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1274 : Fin 3 → Fin 1
s₃₆ₗ1274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1275: 路径 (11, 8, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1275 : Fin 3 → Fin 1
s₃₆ₗ1275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1276: 路径 (11, 8, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1276 : Fin 3 → Fin 1
s₃₆ₗ1276 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1277: 路径 (11, 8, 5, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1277 : Fin 3 → Fin 1
s₃₆ₗ1277 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1278: 路径 (11, 8, 5, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1278 : Fin 3 → Fin 1
s₃₆ₗ1278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1279: 路径 (11, 8, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1279 : Fin 2 → Fin 1
s₃₆ₗ1279 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1280: 路径 (11, 8, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1280 : Fin 3 → Fin 1
s₃₆ₗ1280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1281: 路径 (11, 8, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1281 : Fin 3 → Fin 1
s₃₆ₗ1281 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1282: 路径 (11, 8, 5, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1282 : Fin 3 → Fin 1
s₃₆ₗ1282 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1283: 路径 (11, 8, 5, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1283 : Fin 3 → Fin 1
s₃₆ₗ1283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1284: 路径 (11, 8, 5, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1284 : Fin 3 → Fin 1
s₃₆ₗ1284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1285: 路径 (11, 8, 5, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1285 : Fin 3 → Fin 1
s₃₆ₗ1285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1286: 路径 (11, 8, 5, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1286 : Fin 3 → Fin 1
s₃₆ₗ1286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1287: 路径 (11, 8, 5, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1287 : Fin 3 → Fin 1
s₃₆ₗ1287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1288: 路径 (11, 8, 5, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1288 : Fin 2 → Fin 1
s₃₆ₗ1288 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1289: 路径 (11, 8, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1289 : Fin 2 → Fin 1
s₃₆ₗ1289 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1290: 路径 (11, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1290 : Fin 3 → Fin 1
s₃₆ₗ1290 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1291: 路径 (11, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1291 : Fin 3 → Fin 1
s₃₆ₗ1291 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1292: 路径 (11, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1292 : Fin 3 → Fin 1
s₃₆ₗ1292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1293: 路径 (11, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1293 : Fin 3 → Fin 1
s₃₆ₗ1293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1294: 路径 (11, 8, 5, 4, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1294 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1294 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1294 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1294 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1294 fzero fzero = refl
orth₃₆ₗ1294 fzero (fsuc fzero) = refl
orth₃₆ₗ1294 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1294 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1294 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1294 = line-bound≡ B₃₆ A₃₆ₗ1294 9 refl

--   叶 1295: 路径 (11, 8, 5, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1295 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1295 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1295 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1295 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1295 fzero fzero = refl
orth₃₆ₗ1295 fzero (fsuc fzero) = refl
orth₃₆ₗ1295 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1295 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1295 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1295 = line-bound≡ B₃₆ A₃₆ₗ1295 9 refl

--   叶 1296: 路径 (11, 8, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1296 : Fin 2 → Fin 1
s₃₆ₗ1296 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1297: 路径 (11, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1297 : Fin 2 → Fin 1
s₃₆ₗ1297 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1298: 路径 (11, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1298 : Fin 3 → Fin 1
s₃₆ₗ1298 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1299: 路径 (11, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1299 : Fin 3 → Fin 1
s₃₆ₗ1299 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1300: 路径 (11, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1300 : Fin 3 → Fin 1
s₃₆ₗ1300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1301: 路径 (11, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1301 : Fin 3 → Fin 1
s₃₆ₗ1301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1302: 路径 (11, 8, 6, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1302 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1302 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1302 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1302 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1302 fzero fzero = refl
orth₃₆ₗ1302 fzero (fsuc fzero) = refl
orth₃₆ₗ1302 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1302 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1302 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1302 = line-bound≡ B₃₆ A₃₆ₗ1302 9 refl

--   叶 1303: 路径 (11, 8, 6, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1303 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1303 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1303 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1303 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1303 fzero fzero = refl
orth₃₆ₗ1303 fzero (fsuc fzero) = refl
orth₃₆ₗ1303 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1303 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1303 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1303 = line-bound≡ B₃₆ A₃₆ₗ1303 9 refl

--   叶 1304: 路径 (11, 8, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1304 : Fin 3 → Fin 1
s₃₆ₗ1304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1305: 路径 (11, 8, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1305 : Fin 3 → Fin 1
s₃₆ₗ1305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1306: 路径 (11, 8, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1306 : Fin 3 → Fin 1
s₃₆ₗ1306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1307: 路径 (11, 8, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1307 : Fin 3 → Fin 1
s₃₆ₗ1307 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1308: 路径 (11, 8, 6, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1308 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1308 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1308 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1308 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1308 fzero fzero = refl
orth₃₆ₗ1308 fzero (fsuc fzero) = refl
orth₃₆ₗ1308 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1308 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1308 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1308 = line-bound≡ B₃₆ A₃₆ₗ1308 9 refl

--   叶 1309: 路径 (11, 8, 6, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1309 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1309 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1309 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1309 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1309 fzero fzero = refl
orth₃₆ₗ1309 fzero (fsuc fzero) = refl
orth₃₆ₗ1309 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1309 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1309 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1309 = line-bound≡ B₃₆ A₃₆ₗ1309 9 refl

--   叶 1310: 路径 (11, 8, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1310 : Fin 2 → Fin 1
s₃₆ₗ1310 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1311: 路径 (11, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1311 : Fin 3 → Fin 1
s₃₆ₗ1311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1312: 路径 (11, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1312 : Fin 3 → Fin 1
s₃₆ₗ1312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1313: 路径 (11, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1313 : Fin 3 → Fin 1
s₃₆ₗ1313 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1314: 路径 (11, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1314 : Fin 3 → Fin 1
s₃₆ₗ1314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1315: 路径 (11, 8, 6, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1315 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1315 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1315 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1315 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1315 fzero fzero = refl
orth₃₆ₗ1315 fzero (fsuc fzero) = refl
orth₃₆ₗ1315 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1315 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1315 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1315 = line-bound≡ B₃₆ A₃₆ₗ1315 9 refl

--   叶 1316: 路径 (11, 8, 6, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1316 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1316 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1316 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1316 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1316 fzero fzero = refl
orth₃₆ₗ1316 fzero (fsuc fzero) = refl
orth₃₆ₗ1316 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1316 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1316 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1316 = line-bound≡ B₃₆ A₃₆ₗ1316 9 refl

--   叶 1317: 路径 (11, 8, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1317 : Fin 3 → Fin 1
s₃₆ₗ1317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1318: 路径 (11, 8, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1318 : Fin 3 → Fin 1
s₃₆ₗ1318 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1319: 路径 (11, 8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1319 : Fin 3 → Fin 1
s₃₆ₗ1319 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1320: 路径 (11, 8, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1320 : Fin 3 → Fin 1
s₃₆ₗ1320 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1321: 路径 (11, 8, 6, 5, 4, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1321 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1321 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1321 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1321 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1321 fzero fzero = refl
orth₃₆ₗ1321 fzero (fsuc fzero) = refl
orth₃₆ₗ1321 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1321 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1321 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1321 = line-bound≡ B₃₆ A₃₆ₗ1321 9 refl

--   叶 1322: 路径 (11, 8, 6, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1322 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1322 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1322 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1322 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1322 fzero fzero = refl
orth₃₆ₗ1322 fzero (fsuc fzero) = refl
orth₃₆ₗ1322 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1322 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1322 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1322 = line-bound≡ B₃₆ A₃₆ₗ1322 9 refl

--   叶 1323: 路径 (11, 8, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1323 : Fin 2 → Fin 1
s₃₆ₗ1323 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1324: 路径 (11, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1324 : Fin 2 → Fin 1
s₃₆ₗ1324 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1325: 路径 (11, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1325 : Fin 2 → Fin 1
s₃₆ₗ1325 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1326: 路径 (11, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1326 : Fin 3 → Fin 1
s₃₆ₗ1326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1327: 路径 (11, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1327 : Fin 3 → Fin 1
s₃₆ₗ1327 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1328: 路径 (11, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1328 : Fin 3 → Fin 1
s₃₆ₗ1328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1329: 路径 (11, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1329 : Fin 3 → Fin 1
s₃₆ₗ1329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1330: 路径 (11, 8, 7, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1330 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1330 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1330 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1330 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1330 fzero fzero = refl
orth₃₆ₗ1330 fzero (fsuc fzero) = refl
orth₃₆ₗ1330 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1330 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1330 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1330 = line-bound≡ B₃₆ A₃₆ₗ1330 9 refl

--   叶 1331: 路径 (11, 8, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1331 : Fin 3 → Fin 1
s₃₆ₗ1331 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1332: 路径 (11, 8, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1332 : Fin 3 → Fin 1
s₃₆ₗ1332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1333: 路径 (11, 8, 7, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1333 : Fin 3 → Fin 1
s₃₆ₗ1333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1334: 路径 (11, 8, 7, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1334 : Fin 3 → Fin 1
s₃₆ₗ1334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1335: 路径 (11, 8, 7, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1335 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1335 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1335 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1335 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1335 fzero fzero = refl
orth₃₆ₗ1335 fzero (fsuc fzero) = refl
orth₃₆ₗ1335 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1335 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1335 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1335 = line-bound≡ B₃₆ A₃₆ₗ1335 9 refl

--   叶 1336: 路径 (11, 8, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1336 : Fin 2 → Fin 1
s₃₆ₗ1336 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1337: 路径 (11, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1337 : Fin 3 → Fin 1
s₃₆ₗ1337 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1338: 路径 (11, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1338 : Fin 3 → Fin 1
s₃₆ₗ1338 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1339: 路径 (11, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1339 : Fin 3 → Fin 1
s₃₆ₗ1339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1340: 路径 (11, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1340 : Fin 3 → Fin 1
s₃₆ₗ1340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1341: 路径 (11, 8, 7, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1341 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1341 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1341 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1341 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1341 fzero fzero = refl
orth₃₆ₗ1341 fzero (fsuc fzero) = refl
orth₃₆ₗ1341 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1341 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1341 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1341 = line-bound≡ B₃₆ A₃₆ₗ1341 9 refl

--   叶 1342: 路径 (11, 8, 7, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1342 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1342 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1342 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1342 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1342 fzero fzero = refl
orth₃₆ₗ1342 fzero (fsuc fzero) = refl
orth₃₆ₗ1342 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1342 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1342 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1342 = line-bound≡ B₃₆ A₃₆ₗ1342 9 refl

--   叶 1343: 路径 (11, 8, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1343 : Fin 2 → Fin 1
s₃₆ₗ1343 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1344: 路径 (11, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1344 : Fin 3 → Fin 1
s₃₆ₗ1344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1345: 路径 (11, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1345 : Fin 3 → Fin 1
s₃₆ₗ1345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1346: 路径 (11, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1346 : Fin 3 → Fin 1
s₃₆ₗ1346 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1347: 路径 (11, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1347 : Fin 3 → Fin 1
s₃₆ₗ1347 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1348: 路径 (11, 8, 7, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1348 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1348 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1348 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1348 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1348 fzero fzero = refl
orth₃₆ₗ1348 fzero (fsuc fzero) = refl
orth₃₆ₗ1348 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1348 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1348 = line-bound≡ B₃₆ A₃₆ₗ1348 9 refl

--   叶 1349: 路径 (11, 8, 7, 5, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1349 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1349 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1349 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1349 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1349 fzero fzero = refl
orth₃₆ₗ1349 fzero (fsuc fzero) = refl
orth₃₆ₗ1349 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1349 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1349 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1349 = line-bound≡ B₃₆ A₃₆ₗ1349 9 refl

--   叶 1350: 路径 (11, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1350 : Fin 3 → Fin 1
s₃₆ₗ1350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1351: 路径 (11, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1351 : Fin 3 → Fin 1
s₃₆ₗ1351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1352: 路径 (11, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1352 : Fin 3 → Fin 1
s₃₆ₗ1352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1353: 路径 (11, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1353 : Fin 3 → Fin 1
s₃₆ₗ1353 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1354: 路径 (11, 8, 7, 5, 4, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1354 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1354 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1354 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1354 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1354 fzero fzero = refl
orth₃₆ₗ1354 fzero (fsuc fzero) = refl
orth₃₆ₗ1354 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1354 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1354 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1354 = line-bound≡ B₃₆ A₃₆ₗ1354 9 refl

--   叶 1355: 路径 (11, 8, 7, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1355 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1355 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1355 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1355 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1355 fzero fzero = refl
orth₃₆ₗ1355 fzero (fsuc fzero) = refl
orth₃₆ₗ1355 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1355 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1355 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1355 = line-bound≡ B₃₆ A₃₆ₗ1355 9 refl

--   叶 1356: 路径 (11, 8, 7, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1356 : Fin 2 → Fin 1
s₃₆ₗ1356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1357: 路径 (11, 8, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1357 : Fin 2 → Fin 1
s₃₆ₗ1357 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1358: 路径 (11, 8, 7, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1358 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1358 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1358 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1358 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1358 fzero fzero = refl
orth₃₆ₗ1358 fzero (fsuc fzero) = refl
orth₃₆ₗ1358 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1358 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1358 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1358 = line-bound≡ B₃₆ A₃₆ₗ1358 9 refl

--   叶 1359: 路径 (11, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1359 : Fin 2 → Fin 1
s₃₆ₗ1359 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1360: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1360 : Fin 2 → Fin 1
s₃₆ₗ1360 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1361: 路径 (11, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1361 : Fin 3 → Fin 1
s₃₆ₗ1361 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1362: 路径 (11, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1362 : Fin 3 → Fin 1
s₃₆ₗ1362 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1363: 路径 (11, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1363 : Fin 3 → Fin 1
s₃₆ₗ1363 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1364: 路径 (11, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1364 : Fin 3 → Fin 1
s₃₆ₗ1364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1365: 路径 (11, 9, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1365 : Fin 3 → Fin 1
s₃₆ₗ1365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1366: 路径 (11, 9, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1366 : Fin 3 → Fin 1
s₃₆ₗ1366 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1367: 路径 (11, 9, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1367 : Fin 3 → Fin 1
s₃₆ₗ1367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1368: 路径 (11, 9, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1368 : Fin 3 → Fin 1
s₃₆ₗ1368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1369: 路径 (11, 9, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1369 : Fin 2 → Fin 1
s₃₆ₗ1369 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1370: 路径 (11, 9, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1370 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1370 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1370 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1370 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1370 fzero fzero = refl
orth₃₆ₗ1370 fzero (fsuc fzero) = refl
orth₃₆ₗ1370 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1370 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1370 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1370 = line-bound≡ B₃₆ A₃₆ₗ1370 9 refl

--   叶 1371: 路径 (11, 9, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1371 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1371 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1371 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1371 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1371 fzero fzero = refl
orth₃₆ₗ1371 fzero (fsuc fzero) = refl
orth₃₆ₗ1371 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1371 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1371 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1371 = line-bound≡ B₃₆ A₃₆ₗ1371 9 refl

--   叶 1372: 路径 (11, 9, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1372 : Fin 3 → Fin 1
s₃₆ₗ1372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1373: 路径 (11, 9, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1373 : Fin 3 → Fin 1
s₃₆ₗ1373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1374: 路径 (11, 9, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1374 : Fin 3 → Fin 1
s₃₆ₗ1374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1375: 路径 (11, 9, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1375 : Fin 3 → Fin 1
s₃₆ₗ1375 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1376: 路径 (11, 9, 5, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1376 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1376 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1376 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1376 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1376 fzero fzero = refl
orth₃₆ₗ1376 fzero (fsuc fzero) = refl
orth₃₆ₗ1376 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1376 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1376 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1376 = line-bound≡ B₃₆ A₃₆ₗ1376 9 refl

--   叶 1377: 路径 (11, 9, 5, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1377 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1377 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1377 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1377 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1377 fzero fzero = refl
orth₃₆ₗ1377 fzero (fsuc fzero) = refl
orth₃₆ₗ1377 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1377 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1377 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1377 = line-bound≡ B₃₆ A₃₆ₗ1377 9 refl

--   叶 1378: 路径 (11, 9, 5, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1378 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1378 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1378 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1378 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1378 fzero fzero = refl
orth₃₆ₗ1378 fzero (fsuc fzero) = refl
orth₃₆ₗ1378 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1378 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1378 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1378 = line-bound≡ B₃₆ A₃₆ₗ1378 9 refl

--   叶 1379: 路径 (11, 9, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1379 : Fin 2 → Fin 1
s₃₆ₗ1379 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1380: 路径 (11, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1380 : Fin 3 → Fin 1
s₃₆ₗ1380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1381: 路径 (11, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1381 : Fin 3 → Fin 1
s₃₆ₗ1381 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1382: 路径 (11, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1382 : Fin 3 → Fin 1
s₃₆ₗ1382 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1383: 路径 (11, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1383 : Fin 3 → Fin 1
s₃₆ₗ1383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1384: 路径 (11, 9, 6, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1384 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1384 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1384 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1384 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1384 fzero fzero = refl
orth₃₆ₗ1384 fzero (fsuc fzero) = refl
orth₃₆ₗ1384 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1384 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1384 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1384 = line-bound≡ B₃₆ A₃₆ₗ1384 9 refl

--   叶 1385: 路径 (11, 9, 6, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1385 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1385 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1385 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1385 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1385 fzero fzero = refl
orth₃₆ₗ1385 fzero (fsuc fzero) = refl
orth₃₆ₗ1385 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1385 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1385 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1385 = line-bound≡ B₃₆ A₃₆ₗ1385 9 refl

--   叶 1386: 路径 (11, 9, 6, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1386 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1386 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1386 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1386 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1386 fzero fzero = refl
orth₃₆ₗ1386 fzero (fsuc fzero) = refl
orth₃₆ₗ1386 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1386 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1386 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1386 = line-bound≡ B₃₆ A₃₆ₗ1386 9 refl

--   叶 1387: 路径 (11, 9, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1387 : Fin 3 → Fin 1
s₃₆ₗ1387 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1388: 路径 (11, 9, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1388 : Fin 3 → Fin 1
s₃₆ₗ1388 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1389: 路径 (11, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1389 : Fin 3 → Fin 1
s₃₆ₗ1389 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1390: 路径 (11, 9, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1390 : Fin 3 → Fin 1
s₃₆ₗ1390 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1391: 路径 (11, 9, 6, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1391 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1391 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1391 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1391 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1391 fzero fzero = refl
orth₃₆ₗ1391 fzero (fsuc fzero) = refl
orth₃₆ₗ1391 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1391 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1391 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1391 = line-bound≡ B₃₆ A₃₆ₗ1391 9 refl

--   叶 1392: 路径 (11, 9, 6, 5, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1392 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1392 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1392 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1392 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1392 fzero fzero = refl
orth₃₆ₗ1392 fzero (fsuc fzero) = refl
orth₃₆ₗ1392 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1392 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1392 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1392 = line-bound≡ B₃₆ A₃₆ₗ1392 9 refl

--   叶 1393: 路径 (11, 9, 6, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1393 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1393 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1393 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1393 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1393 fzero fzero = refl
orth₃₆ₗ1393 fzero (fsuc fzero) = refl
orth₃₆ₗ1393 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1393 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1393 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1393 = line-bound≡ B₃₆ A₃₆ₗ1393 9 refl

--   叶 1394: 路径 (11, 9, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1394 : Fin 2 → Fin 1
s₃₆ₗ1394 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1395: 路径 (11, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1395 : Fin 2 → Fin 1
s₃₆ₗ1395 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1396: 路径 (11, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1396 : Fin 3 → Fin 1
s₃₆ₗ1396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1397: 路径 (11, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1397 : Fin 3 → Fin 1
s₃₆ₗ1397 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1398: 路径 (11, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1398 : Fin 3 → Fin 1
s₃₆ₗ1398 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1399: 路径 (11, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1399 : Fin 3 → Fin 1
s₃₆ₗ1399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1400: 路径 (11, 9, 7, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1400 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1400 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1400 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1400 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1400 fzero fzero = refl
orth₃₆ₗ1400 fzero (fsuc fzero) = refl
orth₃₆ₗ1400 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1400 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1400 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1400 = line-bound≡ B₃₆ A₃₆ₗ1400 9 refl

--   叶 1401: 路径 (11, 9, 7, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1401 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1401 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1401 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1401 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1401 fzero fzero = refl
orth₃₆ₗ1401 fzero (fsuc fzero) = refl
orth₃₆ₗ1401 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1401 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1401 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1401 = line-bound≡ B₃₆ A₃₆ₗ1401 9 refl

--   叶 1402: 路径 (11, 9, 7, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1402 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1402 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1402 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1402 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1402 fzero fzero = refl
orth₃₆ₗ1402 fzero (fsuc fzero) = refl
orth₃₆ₗ1402 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1402 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1402 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1402 = line-bound≡ B₃₆ A₃₆ₗ1402 9 refl

--   叶 1403: 路径 (11, 9, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1403 : Fin 3 → Fin 1
s₃₆ₗ1403 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1404: 路径 (11, 9, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1404 : Fin 3 → Fin 1
s₃₆ₗ1404 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1405: 路径 (11, 9, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1405 : Fin 3 → Fin 1
s₃₆ₗ1405 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1406: 路径 (11, 9, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1406 : Fin 3 → Fin 1
s₃₆ₗ1406 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1407: 路径 (11, 9, 7, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1407 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1407 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1407 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1407 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1407 fzero fzero = refl
orth₃₆ₗ1407 fzero (fsuc fzero) = refl
orth₃₆ₗ1407 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1407 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1407 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1407 = line-bound≡ B₃₆ A₃₆ₗ1407 9 refl

--   叶 1408: 路径 (11, 9, 7, 5, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1408 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1408 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1408 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1408 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1408 fzero fzero = refl
orth₃₆ₗ1408 fzero (fsuc fzero) = refl
orth₃₆ₗ1408 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1408 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1408 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1408 = line-bound≡ B₃₆ A₃₆ₗ1408 9 refl

--   叶 1409: 路径 (11, 9, 7, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1409 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1409 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1409 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1409 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1409 fzero fzero = refl
orth₃₆ₗ1409 fzero (fsuc fzero) = refl
orth₃₆ₗ1409 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1409 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1409 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1409 = line-bound≡ B₃₆ A₃₆ₗ1409 9 refl

--   叶 1410: 路径 (11, 9, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1410 : Fin 2 → Fin 1
s₃₆ₗ1410 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1411: 路径 (11, 9, 7, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1411 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1411 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1411 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1411 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1411 fzero fzero = refl
orth₃₆ₗ1411 fzero (fsuc fzero) = refl
orth₃₆ₗ1411 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1411 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1411 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1411 = line-bound≡ B₃₆ A₃₆ₗ1411 9 refl

--   叶 1412: 路径 (11, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1412 : Fin 2 → Fin 1
s₃₆ₗ1412 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1413: 路径 (11, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1413 : Fin 3 → Fin 1
s₃₆ₗ1413 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1414: 路径 (11, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1414 : Fin 3 → Fin 1
s₃₆ₗ1414 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1415: 路径 (11, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1415 : Fin 3 → Fin 1
s₃₆ₗ1415 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1416: 路径 (11, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1416 : Fin 3 → Fin 1
s₃₆ₗ1416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1417: 路径 (11, 9, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1417 : Fin 3 → Fin 1
s₃₆ₗ1417 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1418: 路径 (11, 9, 8, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1418 : Fin 3 → Fin 1
s₃₆ₗ1418 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1419: 路径 (11, 9, 8, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1419 : Fin 3 → Fin 1
s₃₆ₗ1419 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1420: 路径 (11, 9, 8, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1420 : Fin 3 → Fin 1
s₃₆ₗ1420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1421: 路径 (11, 9, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1421 : Fin 2 → Fin 1
s₃₆ₗ1421 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1422: 路径 (11, 9, 8, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1422 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1422 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1422 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1422 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1422 fzero fzero = refl
orth₃₆ₗ1422 fzero (fsuc fzero) = refl
orth₃₆ₗ1422 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1422 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1422 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1422 = line-bound≡ B₃₆ A₃₆ₗ1422 9 refl

--   叶 1423: 路径 (11, 9, 8, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1423 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1423 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1423 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1423 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1423 fzero fzero = refl
orth₃₆ₗ1423 fzero (fsuc fzero) = refl
orth₃₆ₗ1423 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1423 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1423 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1423 = line-bound≡ B₃₆ A₃₆ₗ1423 9 refl

--   叶 1424: 路径 (11, 9, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1424 : Fin 3 → Fin 1
s₃₆ₗ1424 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1425: 路径 (11, 9, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1425 : Fin 3 → Fin 1
s₃₆ₗ1425 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1426: 路径 (11, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1426 : Fin 3 → Fin 1
s₃₆ₗ1426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1427: 路径 (11, 9, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1427 : Fin 3 → Fin 1
s₃₆ₗ1427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1428: 路径 (11, 9, 8, 5, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1428 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1428 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1428 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1428 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1428 fzero fzero = refl
orth₃₆ₗ1428 fzero (fsuc fzero) = refl
orth₃₆ₗ1428 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1428 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1428 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1428 = line-bound≡ B₃₆ A₃₆ₗ1428 9 refl

--   叶 1429: 路径 (11, 9, 8, 5, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1429 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1429 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1429 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1429 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1429 fzero fzero = refl
orth₃₆ₗ1429 fzero (fsuc fzero) = refl
orth₃₆ₗ1429 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1429 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1429 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1429 = line-bound≡ B₃₆ A₃₆ₗ1429 9 refl

--   叶 1430: 路径 (11, 9, 8, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1430 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1430 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1430 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1430 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1430 fzero fzero = refl
orth₃₆ₗ1430 fzero (fsuc fzero) = refl
orth₃₆ₗ1430 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1430 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1430 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1430 = line-bound≡ B₃₆ A₃₆ₗ1430 9 refl

--   叶 1431: 路径 (11, 9, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1431 : Fin 2 → Fin 1
s₃₆ₗ1431 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1432: 路径 (11, 9, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1432 : Fin 3 → Fin 1
s₃₆ₗ1432 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1433: 路径 (11, 9, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1433 : Fin 3 → Fin 1
s₃₆ₗ1433 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1434: 路径 (11, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1434 : Fin 3 → Fin 1
s₃₆ₗ1434 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1435: 路径 (11, 9, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1435 : Fin 3 → Fin 1
s₃₆ₗ1435 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1436: 路径 (11, 9, 8, 6, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1436 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1436 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1436 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1436 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1436 fzero fzero = refl
orth₃₆ₗ1436 fzero (fsuc fzero) = refl
orth₃₆ₗ1436 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1436 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1436 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1436 = line-bound≡ B₃₆ A₃₆ₗ1436 9 refl

--   叶 1437: 路径 (11, 9, 8, 6, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1437 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1437 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1437 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1437 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1437 fzero fzero = refl
orth₃₆ₗ1437 fzero (fsuc fzero) = refl
orth₃₆ₗ1437 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1437 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1437 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1437 = line-bound≡ B₃₆ A₃₆ₗ1437 9 refl

--   叶 1438: 路径 (11, 9, 8, 6, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1438 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1438 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1438 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1438 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1438 fzero fzero = refl
orth₃₆ₗ1438 fzero (fsuc fzero) = refl
orth₃₆ₗ1438 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1438 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1438 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1438 = line-bound≡ B₃₆ A₃₆ₗ1438 9 refl

--   叶 1439: 路径 (11, 9, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1439 : Fin 3 → Fin 1
s₃₆ₗ1439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1440: 路径 (11, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1440 : Fin 3 → Fin 1
s₃₆ₗ1440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1441: 路径 (11, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1441 : Fin 3 → Fin 1
s₃₆ₗ1441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1442: 路径 (11, 9, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1442 : Fin 3 → Fin 1
s₃₆ₗ1442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1443: 路径 (11, 9, 8, 6, 5, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1443 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1443 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1443 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1443 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1443 fzero fzero = refl
orth₃₆ₗ1443 fzero (fsuc fzero) = refl
orth₃₆ₗ1443 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1443 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1443 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1443 = line-bound≡ B₃₆ A₃₆ₗ1443 9 refl

--   叶 1444: 路径 (11, 9, 8, 6, 5, 3), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1444 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1444 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1444 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1444 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1444 fzero fzero = refl
orth₃₆ₗ1444 fzero (fsuc fzero) = refl
orth₃₆ₗ1444 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1444 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1444 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1444 = line-bound≡ B₃₆ A₃₆ₗ1444 9 refl

--   叶 1445: 路径 (11, 9, 8, 6, 5, 4), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1445 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1445 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1445 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1445 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1445 fzero fzero = refl
orth₃₆ₗ1445 fzero (fsuc fzero) = refl
orth₃₆ₗ1445 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1445 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1445 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1445 = line-bound≡ B₃₆ A₃₆ₗ1445 9 refl

--   叶 1446: 路径 (11, 9, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1446 : Fin 2 → Fin 1
s₃₆ₗ1446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1447: 路径 (11, 9, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1447 : Fin 2 → Fin 1
s₃₆ₗ1447 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1448: 路径 (11, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1448 : Fin 3 → Fin 1
s₃₆ₗ1448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1449: 路径 (11, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1449 : Fin 3 → Fin 1
s₃₆ₗ1449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1450: 路径 (11, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1450 : Fin 3 → Fin 1
s₃₆ₗ1450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1451: 路径 (11, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1451 : Fin 3 → Fin 1
s₃₆ₗ1451 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1452: 路径 (11, 9, 8, 7, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1452 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1452 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1452 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1452 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1452 fzero fzero = refl
orth₃₆ₗ1452 fzero (fsuc fzero) = refl
orth₃₆ₗ1452 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1452 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1452 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1452 = line-bound≡ B₃₆ A₃₆ₗ1452 9 refl

--   叶 1453: 路径 (11, 9, 8, 7, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1453 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1453 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1453 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1453 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1453 fzero fzero = refl
orth₃₆ₗ1453 fzero (fsuc fzero) = refl
orth₃₆ₗ1453 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1453 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1453 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1453 = line-bound≡ B₃₆ A₃₆ₗ1453 9 refl

--   叶 1454: 路径 (11, 9, 8, 7, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1454 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1454 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1454 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1454 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1454 fzero fzero = refl
orth₃₆ₗ1454 fzero (fsuc fzero) = refl
orth₃₆ₗ1454 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1454 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1454 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1454 = line-bound≡ B₃₆ A₃₆ₗ1454 9 refl

--   叶 1455: 路径 (11, 9, 8, 7, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1455 : Fin 3 → Fin 1
s₃₆ₗ1455 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1456: 路径 (11, 9, 8, 7, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1456 : Fin 3 → Fin 1
s₃₆ₗ1456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1457: 路径 (11, 9, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1457 : Fin 3 → Fin 1
s₃₆ₗ1457 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1458: 路径 (11, 9, 8, 7, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1458 : Fin 3 → Fin 1
s₃₆ₗ1458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1459: 路径 (11, 9, 8, 7, 5, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1459 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1459 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1459 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1459 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1459 fzero fzero = refl
orth₃₆ₗ1459 fzero (fsuc fzero) = refl
orth₃₆ₗ1459 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1459 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1459 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1459 = line-bound≡ B₃₆ A₃₆ₗ1459 9 refl

--   叶 1460: 路径 (11, 9, 8, 7, 5, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1460 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1460 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1460 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1460 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1460 fzero fzero = refl
orth₃₆ₗ1460 fzero (fsuc fzero) = refl
orth₃₆ₗ1460 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1460 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1460 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1460 = line-bound≡ B₃₆ A₃₆ₗ1460 9 refl

--   叶 1461: 路径 (11, 9, 8, 7, 5, 4), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1461 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1461 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1461 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1461 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1461 fzero fzero = refl
orth₃₆ₗ1461 fzero (fsuc fzero) = refl
orth₃₆ₗ1461 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1461 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1461 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1461 = line-bound≡ B₃₆ A₃₆ₗ1461 9 refl

--   叶 1462: 路径 (11, 9, 8, 7, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1462 : Fin 2 → Fin 1
s₃₆ₗ1462 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1463: 路径 (11, 9, 8, 7, 6), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1463 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1463 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1463 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1463 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1463 fzero fzero = refl
orth₃₆ₗ1463 fzero (fsuc fzero) = refl
orth₃₆ₗ1463 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1463 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1463 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1463 = line-bound≡ B₃₆ A₃₆ₗ1463 9 refl

--   叶 1464: 路径 (11, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1464 : Fin 2 → Fin 1
s₃₆ₗ1464 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1465: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1465 : Fin 2 → Fin 1
s₃₆ₗ1465 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1466: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1466 : Fin 2 → Fin 1
s₃₆ₗ1466 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1467: 路径 (11, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1467 : Fin 3 → Fin 1
s₃₆ₗ1467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1468: 路径 (11, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1468 : Fin 3 → Fin 1
s₃₆ₗ1468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1469: 路径 (11, 10, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1469 : Fin 3 → Fin 1
s₃₆ₗ1469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1470: 路径 (11, 10, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1470 : Fin 3 → Fin 1
s₃₆ₗ1470 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1471: 路径 (11, 10, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1471 : Fin 3 → Fin 1
s₃₆ₗ1471 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1472: 路径 (11, 10, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1472 : Fin 3 → Fin 1
s₃₆ₗ1472 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1473: 路径 (11, 10, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1473 : Fin 3 → Fin 1
s₃₆ₗ1473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1474: 路径 (11, 10, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1474 : Fin 3 → Fin 1
s₃₆ₗ1474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1475: 路径 (11, 10, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1475 : Fin 2 → Fin 1
s₃₆ₗ1475 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1476: 路径 (11, 10, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1476 : Fin 3 → Fin 1
s₃₆ₗ1476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1477: 路径 (11, 10, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1477 : Fin 3 → Fin 1
s₃₆ₗ1477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1478: 路径 (11, 10, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1478 : Fin 3 → Fin 1
s₃₆ₗ1478 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1479: 路径 (11, 10, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1479 : Fin 3 → Fin 1
s₃₆ₗ1479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1480: 路径 (11, 10, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1480 : Fin 3 → Fin 1
s₃₆ₗ1480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1481: 路径 (11, 10, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1481 : Fin 3 → Fin 1
s₃₆ₗ1481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1482: 路径 (11, 10, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1482 : Fin 3 → Fin 1
s₃₆ₗ1482 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1483: 路径 (11, 10, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1483 : Fin 3 → Fin 1
s₃₆ₗ1483 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1484: 路径 (11, 10, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1484 : Fin 2 → Fin 1
s₃₆ₗ1484 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1485: 路径 (11, 10, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1485 : Fin 2 → Fin 1
s₃₆ₗ1485 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1486: 路径 (11, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1486 : Fin 3 → Fin 1
s₃₆ₗ1486 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1487: 路径 (11, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1487 : Fin 3 → Fin 1
s₃₆ₗ1487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1488: 路径 (11, 10, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1488 : Fin 3 → Fin 1
s₃₆ₗ1488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1489: 路径 (11, 10, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1489 : Fin 3 → Fin 1
s₃₆ₗ1489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1490: 路径 (11, 10, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1490 : Fin 3 → Fin 1
s₃₆ₗ1490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1491: 路径 (11, 10, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1491 : Fin 3 → Fin 1
s₃₆ₗ1491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1492: 路径 (11, 10, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1492 : Fin 3 → Fin 1
s₃₆ₗ1492 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1493: 路径 (11, 10, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1493 : Fin 3 → Fin 1
s₃₆ₗ1493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1494: 路径 (11, 10, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1494 : Fin 2 → Fin 1
s₃₆ₗ1494 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1495: 路径 (11, 10, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1495 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1495 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1495 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1495 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1495 fzero fzero = refl
orth₃₆ₗ1495 fzero (fsuc fzero) = refl
orth₃₆ₗ1495 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1495 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1495 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1495 = line-bound≡ B₃₆ A₃₆ₗ1495 9 refl

--   叶 1496: 路径 (11, 10, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1496 : Fin 2 → Fin 1
s₃₆ₗ1496 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1497: 路径 (11, 10, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1497 : Fin 3 → Fin 1
s₃₆ₗ1497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1498: 路径 (11, 10, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1498 : Fin 3 → Fin 1
s₃₆ₗ1498 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1499: 路径 (11, 10, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1499 : Fin 3 → Fin 1
s₃₆ₗ1499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1500: 路径 (11, 10, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1500 : Fin 3 → Fin 1
s₃₆ₗ1500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1501: 路径 (11, 10, 5, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1501 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1501 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1501 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1501 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1501 fzero fzero = refl
orth₃₆ₗ1501 fzero (fsuc fzero) = refl
orth₃₆ₗ1501 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1501 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1501 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1501 = line-bound≡ B₃₆ A₃₆ₗ1501 9 refl

--   叶 1502: 路径 (11, 10, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1502 : Fin 3 → Fin 1
s₃₆ₗ1502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1503: 路径 (11, 10, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1503 : Fin 3 → Fin 1
s₃₆ₗ1503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1504: 路径 (11, 10, 5, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1504 : Fin 3 → Fin 1
s₃₆ₗ1504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1505: 路径 (11, 10, 5, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1505 : Fin 3 → Fin 1
s₃₆ₗ1505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1506: 路径 (11, 10, 5, 3, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1506 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1506 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1506 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1506 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1506 fzero fzero = refl
orth₃₆ₗ1506 fzero (fsuc fzero) = refl
orth₃₆ₗ1506 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1506 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1506 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1506 = line-bound≡ B₃₆ A₃₆ₗ1506 9 refl

--   叶 1507: 路径 (11, 10, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1507 : Fin 2 → Fin 1
s₃₆ₗ1507 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1508: 路径 (11, 10, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1508 : Fin 3 → Fin 1
s₃₆ₗ1508 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1509: 路径 (11, 10, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1509 : Fin 3 → Fin 1
s₃₆ₗ1509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1510: 路径 (11, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1510 : Fin 3 → Fin 1
s₃₆ₗ1510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1511: 路径 (11, 10, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1511 : Fin 3 → Fin 1
s₃₆ₗ1511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1512: 路径 (11, 10, 5, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1512 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1512 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1512 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1512 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1512 fzero fzero = refl
orth₃₆ₗ1512 fzero (fsuc fzero) = refl
orth₃₆ₗ1512 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1512 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1512 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1512 = line-bound≡ B₃₆ A₃₆ₗ1512 9 refl

--   叶 1513: 路径 (11, 10, 5, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1513 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1513 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1513 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1513 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1513 fzero fzero = refl
orth₃₆ₗ1513 fzero (fsuc fzero) = refl
orth₃₆ₗ1513 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1513 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1513 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1513 = line-bound≡ B₃₆ A₃₆ₗ1513 9 refl

--   叶 1514: 路径 (11, 10, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1514 : Fin 2 → Fin 1
s₃₆ₗ1514 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1515: 路径 (11, 10, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1515 : Fin 2 → Fin 1
s₃₆ₗ1515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1516: 路径 (11, 10, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1516 : Fin 3 → Fin 1
s₃₆ₗ1516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1517: 路径 (11, 10, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1517 : Fin 3 → Fin 1
s₃₆ₗ1517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1518: 路径 (11, 10, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1518 : Fin 3 → Fin 1
s₃₆ₗ1518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1519: 路径 (11, 10, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1519 : Fin 3 → Fin 1
s₃₆ₗ1519 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1520: 路径 (11, 10, 6, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1520 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1520 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1520 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1520 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1520 fzero fzero = refl
orth₃₆ₗ1520 fzero (fsuc fzero) = refl
orth₃₆ₗ1520 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1520 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1520 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1520 = line-bound≡ B₃₆ A₃₆ₗ1520 9 refl

--   叶 1521: 路径 (11, 10, 6, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1521 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1521 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1521 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1521 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1521 fzero fzero = refl
orth₃₆ₗ1521 fzero (fsuc fzero) = refl
orth₃₆ₗ1521 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1521 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1521 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1521 = line-bound≡ B₃₆ A₃₆ₗ1521 9 refl

--   叶 1522: 路径 (11, 10, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1522 : Fin 3 → Fin 1
s₃₆ₗ1522 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1523: 路径 (11, 10, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1523 : Fin 3 → Fin 1
s₃₆ₗ1523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1524: 路径 (11, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1524 : Fin 3 → Fin 1
s₃₆ₗ1524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1525: 路径 (11, 10, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1525 : Fin 3 → Fin 1
s₃₆ₗ1525 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1526: 路径 (11, 10, 6, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1526 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1526 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1526 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1526 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1526 fzero fzero = refl
orth₃₆ₗ1526 fzero (fsuc fzero) = refl
orth₃₆ₗ1526 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1526 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1526 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1526 = line-bound≡ B₃₆ A₃₆ₗ1526 9 refl

--   叶 1527: 路径 (11, 10, 6, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1527 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1527 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1527 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1527 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1527 fzero fzero = refl
orth₃₆ₗ1527 fzero (fsuc fzero) = refl
orth₃₆ₗ1527 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1527 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1527 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1527 = line-bound≡ B₃₆ A₃₆ₗ1527 9 refl

--   叶 1528: 路径 (11, 10, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1528 : Fin 2 → Fin 1
s₃₆ₗ1528 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1529: 路径 (11, 10, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1529 : Fin 3 → Fin 1
s₃₆ₗ1529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1530: 路径 (11, 10, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1530 : Fin 3 → Fin 1
s₃₆ₗ1530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1531: 路径 (11, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1531 : Fin 3 → Fin 1
s₃₆ₗ1531 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1532: 路径 (11, 10, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1532 : Fin 3 → Fin 1
s₃₆ₗ1532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1533: 路径 (11, 10, 6, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1533 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1533 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1533 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1533 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1533 fzero fzero = refl
orth₃₆ₗ1533 fzero (fsuc fzero) = refl
orth₃₆ₗ1533 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1533 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1533 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1533 = line-bound≡ B₃₆ A₃₆ₗ1533 9 refl

--   叶 1534: 路径 (11, 10, 6, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1534 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1534 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1534 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1534 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1534 fzero fzero = refl
orth₃₆ₗ1534 fzero (fsuc fzero) = refl
orth₃₆ₗ1534 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1534 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1534 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1534 = line-bound≡ B₃₆ A₃₆ₗ1534 9 refl

--   叶 1535: 路径 (11, 10, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1535 : Fin 3 → Fin 1
s₃₆ₗ1535 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1536: 路径 (11, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1536 : Fin 3 → Fin 1
s₃₆ₗ1536 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1537: 路径 (11, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1537 : Fin 3 → Fin 1
s₃₆ₗ1537 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1538: 路径 (11, 10, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1538 : Fin 3 → Fin 1
s₃₆ₗ1538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1539: 路径 (11, 10, 6, 5, 4, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1539 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1539 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1539 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1539 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1539 fzero fzero = refl
orth₃₆ₗ1539 fzero (fsuc fzero) = refl
orth₃₆ₗ1539 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1539 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1539 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1539 = line-bound≡ B₃₆ A₃₆ₗ1539 9 refl

--   叶 1540: 路径 (11, 10, 6, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1540 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1540 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1540 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1540 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1540 fzero fzero = refl
orth₃₆ₗ1540 fzero (fsuc fzero) = refl
orth₃₆ₗ1540 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1540 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1540 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1540 = line-bound≡ B₃₆ A₃₆ₗ1540 9 refl

--   叶 1541: 路径 (11, 10, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1541 : Fin 2 → Fin 1
s₃₆ₗ1541 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1542: 路径 (11, 10, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1542 : Fin 2 → Fin 1
s₃₆ₗ1542 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1543: 路径 (11, 10, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1543 : Fin 2 → Fin 1
s₃₆ₗ1543 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1544: 路径 (11, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1544 : Fin 3 → Fin 1
s₃₆ₗ1544 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1545: 路径 (11, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1545 : Fin 3 → Fin 1
s₃₆ₗ1545 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1546: 路径 (11, 10, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1546 : Fin 3 → Fin 1
s₃₆ₗ1546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1547: 路径 (11, 10, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1547 : Fin 3 → Fin 1
s₃₆ₗ1547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1548: 路径 (11, 10, 7, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1548 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1548 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1548 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1548 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1548 fzero fzero = refl
orth₃₆ₗ1548 fzero (fsuc fzero) = refl
orth₃₆ₗ1548 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1548 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1548 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1548 = line-bound≡ B₃₆ A₃₆ₗ1548 9 refl

--   叶 1549: 路径 (11, 10, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1549 : Fin 3 → Fin 1
s₃₆ₗ1549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1550: 路径 (11, 10, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1550 : Fin 3 → Fin 1
s₃₆ₗ1550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1551: 路径 (11, 10, 7, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1551 : Fin 3 → Fin 1
s₃₆ₗ1551 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1552: 路径 (11, 10, 7, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1552 : Fin 3 → Fin 1
s₃₆ₗ1552 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1553: 路径 (11, 10, 7, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1553 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1553 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1553 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1553 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1553 fzero fzero = refl
orth₃₆ₗ1553 fzero (fsuc fzero) = refl
orth₃₆ₗ1553 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1553 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1553 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1553 = line-bound≡ B₃₆ A₃₆ₗ1553 9 refl

--   叶 1554: 路径 (11, 10, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1554 : Fin 2 → Fin 1
s₃₆ₗ1554 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1555: 路径 (11, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1555 : Fin 3 → Fin 1
s₃₆ₗ1555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1556: 路径 (11, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1556 : Fin 3 → Fin 1
s₃₆ₗ1556 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1557: 路径 (11, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1557 : Fin 3 → Fin 1
s₃₆ₗ1557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1558: 路径 (11, 10, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1558 : Fin 3 → Fin 1
s₃₆ₗ1558 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1559: 路径 (11, 10, 7, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1559 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1559 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1559 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1559 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1559 fzero fzero = refl
orth₃₆ₗ1559 fzero (fsuc fzero) = refl
orth₃₆ₗ1559 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1559 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1559 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1559 = line-bound≡ B₃₆ A₃₆ₗ1559 9 refl

--   叶 1560: 路径 (11, 10, 7, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1560 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1560 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1560 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1560 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1560 fzero fzero = refl
orth₃₆ₗ1560 fzero (fsuc fzero) = refl
orth₃₆ₗ1560 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1560 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1560 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1560 = line-bound≡ B₃₆ A₃₆ₗ1560 9 refl

--   叶 1561: 路径 (11, 10, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1561 : Fin 2 → Fin 1
s₃₆ₗ1561 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1562: 路径 (11, 10, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1562 : Fin 3 → Fin 1
s₃₆ₗ1562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1563: 路径 (11, 10, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1563 : Fin 3 → Fin 1
s₃₆ₗ1563 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1564: 路径 (11, 10, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1564 : Fin 3 → Fin 1
s₃₆ₗ1564 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1565: 路径 (11, 10, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1565 : Fin 3 → Fin 1
s₃₆ₗ1565 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1566: 路径 (11, 10, 7, 5, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1566 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1566 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1566 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1566 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1566 fzero fzero = refl
orth₃₆ₗ1566 fzero (fsuc fzero) = refl
orth₃₆ₗ1566 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1566 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1566 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1566 = line-bound≡ B₃₆ A₃₆ₗ1566 9 refl

--   叶 1567: 路径 (11, 10, 7, 5, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1567 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1567 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ1567 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1567 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1567 fzero fzero = refl
orth₃₆ₗ1567 fzero (fsuc fzero) = refl
orth₃₆ₗ1567 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1567 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1567 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1567 = line-bound≡ B₃₆ A₃₆ₗ1567 9 refl

--   叶 1568: 路径 (11, 10, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1568 : Fin 3 → Fin 1
s₃₆ₗ1568 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1569: 路径 (11, 10, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1569 : Fin 3 → Fin 1
s₃₆ₗ1569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1570: 路径 (11, 10, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1570 : Fin 3 → Fin 1
s₃₆ₗ1570 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1571: 路径 (11, 10, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1571 : Fin 3 → Fin 1
s₃₆ₗ1571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1572: 路径 (11, 10, 7, 5, 4, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1572 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1572 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1572 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1572 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1572 fzero fzero = refl
orth₃₆ₗ1572 fzero (fsuc fzero) = refl
orth₃₆ₗ1572 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1572 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1572 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1572 = line-bound≡ B₃₆ A₃₆ₗ1572 9 refl

--   叶 1573: 路径 (11, 10, 7, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1573 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1573 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1573 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1573 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1573 fzero fzero = refl
orth₃₆ₗ1573 fzero (fsuc fzero) = refl
orth₃₆ₗ1573 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1573 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1573 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1573 = line-bound≡ B₃₆ A₃₆ₗ1573 9 refl

--   叶 1574: 路径 (11, 10, 7, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1574 : Fin 2 → Fin 1
s₃₆ₗ1574 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1575: 路径 (11, 10, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1575 : Fin 2 → Fin 1
s₃₆ₗ1575 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1576: 路径 (11, 10, 7, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1576 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1576 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1576 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1576 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1576 fzero fzero = refl
orth₃₆ₗ1576 fzero (fsuc fzero) = refl
orth₃₆ₗ1576 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1576 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1576 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1576 = line-bound≡ B₃₆ A₃₆ₗ1576 9 refl

--   叶 1577: 路径 (11, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1577 : Fin 2 → Fin 1
s₃₆ₗ1577 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1578: 路径 (11, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1578 : Fin 3 → Fin 1
s₃₆ₗ1578 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1579: 路径 (11, 10, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1579 : Fin 3 → Fin 1
s₃₆ₗ1579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1580: 路径 (11, 10, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1580 : Fin 3 → Fin 1
s₃₆ₗ1580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1581: 路径 (11, 10, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1581 : Fin 3 → Fin 1
s₃₆ₗ1581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1582: 路径 (11, 10, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1582 : Fin 3 → Fin 1
s₃₆ₗ1582 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1583: 路径 (11, 10, 8, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1583 : Fin 3 → Fin 1
s₃₆ₗ1583 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1584: 路径 (11, 10, 8, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1584 : Fin 3 → Fin 1
s₃₆ₗ1584 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1585: 路径 (11, 10, 8, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1585 : Fin 3 → Fin 1
s₃₆ₗ1585 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1586: 路径 (11, 10, 8, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1586 : Fin 2 → Fin 1
s₃₆ₗ1586 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1587: 路径 (11, 10, 8, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1587 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1587 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1587 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1587 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1587 fzero fzero = refl
orth₃₆ₗ1587 fzero (fsuc fzero) = refl
orth₃₆ₗ1587 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1587 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1587 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1587 = line-bound≡ B₃₆ A₃₆ₗ1587 9 refl

--   叶 1588: 路径 (11, 10, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1588 : Fin 3 → Fin 1
s₃₆ₗ1588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1589: 路径 (11, 10, 8, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1589 : Fin 3 → Fin 1
s₃₆ₗ1589 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1590: 路径 (11, 10, 8, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1590 : Fin 3 → Fin 1
s₃₆ₗ1590 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1591: 路径 (11, 10, 8, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1591 : Fin 3 → Fin 1
s₃₆ₗ1591 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1592: 路径 (11, 10, 8, 4, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1592 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1592 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ1592 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1592 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1592 fzero fzero = refl
orth₃₆ₗ1592 fzero (fsuc fzero) = refl
orth₃₆ₗ1592 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1592 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1592 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1592 = line-bound≡ B₃₆ A₃₆ₗ1592 9 refl

--   叶 1593: 路径 (11, 10, 8, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1593 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1593 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1593 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1593 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1593 fzero fzero = refl
orth₃₆ₗ1593 fzero (fsuc fzero) = refl
orth₃₆ₗ1593 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1593 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1593 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1593 = line-bound≡ B₃₆ A₃₆ₗ1593 9 refl

--   叶 1594: 路径 (11, 10, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1594 : Fin 2 → Fin 1
s₃₆ₗ1594 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1595: 路径 (11, 10, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1595 : Fin 3 → Fin 1
s₃₆ₗ1595 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1596: 路径 (11, 10, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1596 : Fin 3 → Fin 1
s₃₆ₗ1596 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1597: 路径 (11, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1597 : Fin 3 → Fin 1
s₃₆ₗ1597 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1598: 路径 (11, 10, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1598 : Fin 3 → Fin 1
s₃₆ₗ1598 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1599: 路径 (11, 10, 8, 5, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1599 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1599 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1599 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1599 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1599 fzero fzero = refl
orth₃₆ₗ1599 fzero (fsuc fzero) = refl
orth₃₆ₗ1599 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1599 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1599 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1599 = line-bound≡ B₃₆ A₃₆ₗ1599 9 refl

--   叶 1600: 路径 (11, 10, 8, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1600 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1600 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1600 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1600 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1600 fzero fzero = refl
orth₃₆ₗ1600 fzero (fsuc fzero) = refl
orth₃₆ₗ1600 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1600 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1600 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1600 = line-bound≡ B₃₆ A₃₆ₗ1600 9 refl

--   叶 1601: 路径 (11, 10, 8, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1601 : Fin 3 → Fin 1
s₃₆ₗ1601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1602: 路径 (11, 10, 8, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1602 : Fin 3 → Fin 1
s₃₆ₗ1602 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1603: 路径 (11, 10, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1603 : Fin 3 → Fin 1
s₃₆ₗ1603 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1604: 路径 (11, 10, 8, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1604 : Fin 3 → Fin 1
s₃₆ₗ1604 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1605: 路径 (11, 10, 8, 5, 4, 2), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1605 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1605 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1605 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1605 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1605 fzero fzero = refl
orth₃₆ₗ1605 fzero (fsuc fzero) = refl
orth₃₆ₗ1605 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1605 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1605 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1605 = line-bound≡ B₃₆ A₃₆ₗ1605 9 refl

--   叶 1606: 路径 (11, 10, 8, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1606 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1606 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1606 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1606 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1606 fzero fzero = refl
orth₃₆ₗ1606 fzero (fsuc fzero) = refl
orth₃₆ₗ1606 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1606 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1606 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1606 = line-bound≡ B₃₆ A₃₆ₗ1606 9 refl

--   叶 1607: 路径 (11, 10, 8, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1607 : Fin 2 → Fin 1
s₃₆ₗ1607 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1608: 路径 (11, 10, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1608 : Fin 2 → Fin 1
s₃₆ₗ1608 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1609: 路径 (11, 10, 8, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1609 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1609 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1609 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1609 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1609 fzero fzero = refl
orth₃₆ₗ1609 fzero (fsuc fzero) = refl
orth₃₆ₗ1609 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1609 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1609 = line-bound≡ B₃₆ A₃₆ₗ1609 9 refl

--   叶 1610: 路径 (11, 10, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1610 : Fin 3 → Fin 1
s₃₆ₗ1610 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1611: 路径 (11, 10, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1611 : Fin 3 → Fin 1
s₃₆ₗ1611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1612: 路径 (11, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1612 : Fin 3 → Fin 1
s₃₆ₗ1612 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1613: 路径 (11, 10, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1613 : Fin 3 → Fin 1
s₃₆ₗ1613 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1614: 路径 (11, 10, 8, 7, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1614 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1614 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1614 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1614 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1614 fzero fzero = refl
orth₃₆ₗ1614 fzero (fsuc fzero) = refl
orth₃₆ₗ1614 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1614 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1614 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1614 = line-bound≡ B₃₆ A₃₆ₗ1614 9 refl

--   叶 1615: 路径 (11, 10, 8, 7, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1615 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1615 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1615 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1615 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1615 fzero fzero = refl
orth₃₆ₗ1615 fzero (fsuc fzero) = refl
orth₃₆ₗ1615 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1615 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1615 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1615 = line-bound≡ B₃₆ A₃₆ₗ1615 9 refl

--   叶 1616: 路径 (11, 10, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1616 : Fin 3 → Fin 1
s₃₆ₗ1616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1617: 路径 (11, 10, 8, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1617 : Fin 3 → Fin 1
s₃₆ₗ1617 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1618: 路径 (11, 10, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1618 : Fin 3 → Fin 1
s₃₆ₗ1618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1619: 路径 (11, 10, 8, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1619 : Fin 3 → Fin 1
s₃₆ₗ1619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1620: 路径 (11, 10, 8, 7, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1620 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1620 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1620 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1620 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1620 fzero fzero = refl
orth₃₆ₗ1620 fzero (fsuc fzero) = refl
orth₃₆ₗ1620 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1620 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1620 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1620 = line-bound≡ B₃₆ A₃₆ₗ1620 9 refl

--   叶 1621: 路径 (11, 10, 8, 7, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1621 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1621 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1621 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1621 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1621 fzero fzero = refl
orth₃₆ₗ1621 fzero (fsuc fzero) = refl
orth₃₆ₗ1621 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1621 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1621 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1621 = line-bound≡ B₃₆ A₃₆ₗ1621 9 refl

--   叶 1622: 路径 (11, 10, 8, 7, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1622 : Fin 2 → Fin 1
s₃₆ₗ1622 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1623: 路径 (11, 10, 8, 7, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1623 : Fin 3 → Fin 1
s₃₆ₗ1623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1624: 路径 (11, 10, 8, 7, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1624 : Fin 3 → Fin 1
s₃₆ₗ1624 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1625: 路径 (11, 10, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1625 : Fin 3 → Fin 1
s₃₆ₗ1625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1626: 路径 (11, 10, 8, 7, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1626 : Fin 3 → Fin 1
s₃₆ₗ1626 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1627: 路径 (11, 10, 8, 7, 5, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1627 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1627 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1627 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1627 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1627 fzero fzero = refl
orth₃₆ₗ1627 fzero (fsuc fzero) = refl
orth₃₆ₗ1627 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1627 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1627 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1627 = line-bound≡ B₃₆ A₃₆ₗ1627 9 refl

--   叶 1628: 路径 (11, 10, 8, 7, 5, 3), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1628 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1628 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1628 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1628 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1628 fzero fzero = refl
orth₃₆ₗ1628 fzero (fsuc fzero) = refl
orth₃₆ₗ1628 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1628 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1628 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1628 = line-bound≡ B₃₆ A₃₆ₗ1628 9 refl

--   叶 1629: 路径 (11, 10, 8, 7, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1629 : Fin 3 → Fin 1
s₃₆ₗ1629 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1630: 路径 (11, 10, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1630 : Fin 3 → Fin 1
s₃₆ₗ1630 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1631: 路径 (11, 10, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1631 : Fin 3 → Fin 1
s₃₆ₗ1631 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1632: 路径 (11, 10, 8, 7, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1632 : Fin 3 → Fin 1
s₃₆ₗ1632 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1633: 路径 (11, 10, 8, 7, 5, 4, 2), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1633 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1633 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1633 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1633 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1633 fzero fzero = refl
orth₃₆ₗ1633 fzero (fsuc fzero) = refl
orth₃₆ₗ1633 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1633 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1633 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1633 = line-bound≡ B₃₆ A₃₆ₗ1633 9 refl

--   叶 1634: 路径 (11, 10, 8, 7, 5, 4, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1634 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1634 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1634 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1634 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1634 fzero fzero = refl
orth₃₆ₗ1634 fzero (fsuc fzero) = refl
orth₃₆ₗ1634 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1634 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1634 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1634 = line-bound≡ B₃₆ A₃₆ₗ1634 9 refl

--   叶 1635: 路径 (11, 10, 8, 7, 5, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1635 : Fin 2 → Fin 1
s₃₆ₗ1635 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1636: 路径 (11, 10, 8, 7, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1636 : Fin 2 → Fin 1
s₃₆ₗ1636 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1637: 路径 (11, 10, 8, 7, 6), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1637 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1637 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1637 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1637 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1637 fzero fzero = refl
orth₃₆ₗ1637 fzero (fsuc fzero) = refl
orth₃₆ₗ1637 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1637 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1637 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1637 = line-bound≡ B₃₆ A₃₆ₗ1637 9 refl

--   叶 1638: 路径 (11, 10, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1638 : Fin 2 → Fin 1
s₃₆ₗ1638 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1639: 路径 (11, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1639 : Fin 2 → Fin 1
s₃₆ₗ1639 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1640: 路径 (11, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1640 : Fin 3 → Fin 1
s₃₆ₗ1640 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1641: 路径 (11, 10, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1641 : Fin 3 → Fin 1
s₃₆ₗ1641 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1642: 路径 (11, 10, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1642 : Fin 3 → Fin 1
s₃₆ₗ1642 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1643: 路径 (11, 10, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1643 : Fin 3 → Fin 1
s₃₆ₗ1643 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1644: 路径 (11, 10, 9, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1644 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1644 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1644 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1644 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1644 fzero fzero = refl
orth₃₆ₗ1644 fzero (fsuc fzero) = refl
orth₃₆ₗ1644 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1644 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1644 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1644 = line-bound≡ B₃₆ A₃₆ₗ1644 9 refl

--   叶 1645: 路径 (11, 10, 9, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1645 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1645 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1645 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1645 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1645 fzero fzero = refl
orth₃₆ₗ1645 fzero (fsuc fzero) = refl
orth₃₆ₗ1645 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1645 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1645 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1645 = line-bound≡ B₃₆ A₃₆ₗ1645 9 refl

--   叶 1646: 路径 (11, 10, 9, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1646 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1646 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1646 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1646 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1646 fzero fzero = refl
orth₃₆ₗ1646 fzero (fsuc fzero) = refl
orth₃₆ₗ1646 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1646 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1646 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1646 = line-bound≡ B₃₆ A₃₆ₗ1646 9 refl

--   叶 1647: 路径 (11, 10, 9, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1647 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1647 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1647 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1647 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1647 fzero fzero = refl
orth₃₆ₗ1647 fzero (fsuc fzero) = refl
orth₃₆ₗ1647 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1647 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1647 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1647 = line-bound≡ B₃₆ A₃₆ₗ1647 9 refl

--   叶 1648: 路径 (11, 10, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1648 : Fin 3 → Fin 1
s₃₆ₗ1648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1649: 路径 (11, 10, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1649 : Fin 3 → Fin 1
s₃₆ₗ1649 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1650: 路径 (11, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1650 : Fin 3 → Fin 1
s₃₆ₗ1650 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1651: 路径 (11, 10, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1651 : Fin 3 → Fin 1
s₃₆ₗ1651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1652: 路径 (11, 10, 9, 6, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1652 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1652 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1652 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1652 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1652 fzero fzero = refl
orth₃₆ₗ1652 fzero (fsuc fzero) = refl
orth₃₆ₗ1652 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1652 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1652 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1652 = line-bound≡ B₃₆ A₃₆ₗ1652 9 refl

--   叶 1653: 路径 (11, 10, 9, 6, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1653 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1653 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1653 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1653 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1653 fzero fzero = refl
orth₃₆ₗ1653 fzero (fsuc fzero) = refl
orth₃₆ₗ1653 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1653 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1653 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1653 = line-bound≡ B₃₆ A₃₆ₗ1653 9 refl

--   叶 1654: 路径 (11, 10, 9, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1654 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1654 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1654 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1654 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1654 fzero fzero = refl
orth₃₆ₗ1654 fzero (fsuc fzero) = refl
orth₃₆ₗ1654 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1654 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1654 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1654 = line-bound≡ B₃₆ A₃₆ₗ1654 9 refl

--   叶 1655: 路径 (11, 10, 9, 6, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1655 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1655 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1655 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1655 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1655 fzero fzero = refl
orth₃₆ₗ1655 fzero (fsuc fzero) = refl
orth₃₆ₗ1655 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1655 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1655 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1655 = line-bound≡ B₃₆ A₃₆ₗ1655 9 refl

--   叶 1656: 路径 (11, 10, 9, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1656 : Fin 2 → Fin 1
s₃₆ₗ1656 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1657: 路径 (11, 10, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1657 : Fin 3 → Fin 1
s₃₆ₗ1657 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1658: 路径 (11, 10, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1658 : Fin 3 → Fin 1
s₃₆ₗ1658 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1659: 路径 (11, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1659 : Fin 3 → Fin 1
s₃₆ₗ1659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1660: 路径 (11, 10, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1660 : Fin 3 → Fin 1
s₃₆ₗ1660 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1661: 路径 (11, 10, 9, 7, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1661 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1661 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1661 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1661 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1661 fzero fzero = refl
orth₃₆ₗ1661 fzero (fsuc fzero) = refl
orth₃₆ₗ1661 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1661 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1661 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1661 = line-bound≡ B₃₆ A₃₆ₗ1661 9 refl

--   叶 1662: 路径 (11, 10, 9, 7, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1662 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1662 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1662 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1662 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1662 fzero fzero = refl
orth₃₆ₗ1662 fzero (fsuc fzero) = refl
orth₃₆ₗ1662 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1662 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1662 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1662 = line-bound≡ B₃₆ A₃₆ₗ1662 9 refl

--   叶 1663: 路径 (11, 10, 9, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1663 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1663 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1663 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1663 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1663 fzero fzero = refl
orth₃₆ₗ1663 fzero (fsuc fzero) = refl
orth₃₆ₗ1663 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1663 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1663 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1663 = line-bound≡ B₃₆ A₃₆ₗ1663 9 refl

--   叶 1664: 路径 (11, 10, 9, 7, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1664 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1664 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1664 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1664 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1664 fzero fzero = refl
orth₃₆ₗ1664 fzero (fsuc fzero) = refl
orth₃₆ₗ1664 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1664 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1664 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1664 = line-bound≡ B₃₆ A₃₆ₗ1664 9 refl

--   叶 1665: 路径 (11, 10, 9, 7, 6), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1665 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1665 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1665 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1665 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1665 fzero fzero = refl
orth₃₆ₗ1665 fzero (fsuc fzero) = refl
orth₃₆ₗ1665 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1665 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1665 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1665 = line-bound≡ B₃₆ A₃₆ₗ1665 9 refl

--   叶 1666: 路径 (11, 10, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1666 : Fin 2 → Fin 1
s₃₆ₗ1666 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1667: 路径 (11, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1667 : Fin 3 → Fin 1
s₃₆ₗ1667 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1668: 路径 (11, 10, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1668 : Fin 3 → Fin 1
s₃₆ₗ1668 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1669: 路径 (11, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1669 : Fin 3 → Fin 1
s₃₆ₗ1669 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1670: 路径 (11, 10, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1670 : Fin 3 → Fin 1
s₃₆ₗ1670 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1671: 路径 (11, 10, 9, 8, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1671 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1671 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1671 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1671 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1671 fzero fzero = refl
orth₃₆ₗ1671 fzero (fsuc fzero) = refl
orth₃₆ₗ1671 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1671 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1671 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1671 = line-bound≡ B₃₆ A₃₆ₗ1671 9 refl

--   叶 1672: 路径 (11, 10, 9, 8, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1672 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1672 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1672 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1672 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1672 fzero fzero = refl
orth₃₆ₗ1672 fzero (fsuc fzero) = refl
orth₃₆ₗ1672 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1672 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1672 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1672 = line-bound≡ B₃₆ A₃₆ₗ1672 9 refl

--   叶 1673: 路径 (11, 10, 9, 8, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1673 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1673 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1673 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1673 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1673 fzero fzero = refl
orth₃₆ₗ1673 fzero (fsuc fzero) = refl
orth₃₆ₗ1673 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1673 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1673 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1673 = line-bound≡ B₃₆ A₃₆ₗ1673 9 refl

--   叶 1674: 路径 (11, 10, 9, 8, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1674 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1674 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1674 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1674 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ1674 fzero fzero = refl
orth₃₆ₗ1674 fzero (fsuc fzero) = refl
orth₃₆ₗ1674 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1674 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1674 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1674 = line-bound≡ B₃₆ A₃₆ₗ1674 9 refl

--   叶 1675: 路径 (11, 10, 9, 8, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1675 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1675 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ1675 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1675 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1675 fzero fzero = refl
orth₃₆ₗ1675 fzero (fsuc fzero) = refl
orth₃₆ₗ1675 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1675 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1675 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1675 = line-bound≡ B₃₆ A₃₆ₗ1675 9 refl

--   叶 1676: 路径 (11, 10, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1676 : Fin 3 → Fin 1
s₃₆ₗ1676 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1677: 路径 (11, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1677 : Fin 3 → Fin 1
s₃₆ₗ1677 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1678: 路径 (11, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1678 : Fin 3 → Fin 1
s₃₆ₗ1678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1679: 路径 (11, 10, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1679 : Fin 3 → Fin 1
s₃₆ₗ1679 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1680: 路径 (11, 10, 9, 8, 7, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1680 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1680 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1680 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1680 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1680 fzero fzero = refl
orth₃₆ₗ1680 fzero (fsuc fzero) = refl
orth₃₆ₗ1680 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1680 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1680 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1680 = line-bound≡ B₃₆ A₃₆ₗ1680 9 refl

--   叶 1681: 路径 (11, 10, 9, 8, 7, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1681 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1681 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1681 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1681 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1681 fzero fzero = refl
orth₃₆ₗ1681 fzero (fsuc fzero) = refl
orth₃₆ₗ1681 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1681 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1681 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1681 = line-bound≡ B₃₆ A₃₆ₗ1681 9 refl

--   叶 1682: 路径 (11, 10, 9, 8, 7, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1682 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1682 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ1682 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1682 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1682 fzero fzero = refl
orth₃₆ₗ1682 fzero (fsuc fzero) = refl
orth₃₆ₗ1682 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1682 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1682 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1682 = line-bound≡ B₃₆ A₃₆ₗ1682 9 refl

--   叶 1683: 路径 (11, 10, 9, 8, 7, 5), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1683 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1683 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ1683 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1683 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ1683 fzero fzero = refl
orth₃₆ₗ1683 fzero (fsuc fzero) = refl
orth₃₆ₗ1683 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1683 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1683 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1683 = line-bound≡ B₃₆ A₃₆ₗ1683 9 refl

--   叶 1684: 路径 (11, 10, 9, 8, 7, 6), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ1684 : Fin 1 → Fin 3 → Trit
A₃₆ₗ1684 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ1684 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ1684 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1684 fzero fzero = refl
orth₃₆ₗ1684 fzero (fsuc fzero) = refl
orth₃₆ₗ1684 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ1684 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ1684 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ1684 = line-bound≡ B₃₆ A₃₆ₗ1684 9 refl

--   叶 1685: 路径 (11, 10, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1685 : Fin 2 → Fin 1
s₃₆ₗ1685 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1686: 路径 (11, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1686 : Fin 2 → Fin 1
s₃₆ₗ1686 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1687: 路径 (11, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ1687 : Fin 2 → Fin 1
s₃₆ₗ1687 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1688: 路径 (11, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₆ₗ1688 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₆ₚ10 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1688 fzero fzero = refl
orth₃₆ₗ1688 fzero (fsuc fzero) = refl
orth₃₆ₗ1688 (fsuc fzero) fzero = refl
orth₃₆ₗ1688 (fsuc fzero) (fsuc fzero) = refl

--   叶 1689: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₃₆ₗ1689 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₆ₚ11 c k) ⊗ (ω₃₆ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ1689 fzero fzero = refl
orth₃₆ₗ1689 fzero (fsuc fzero) = refl
orth₃₆ₗ1689 (fsuc fzero) fzero = refl
orth₃₆ₗ1689 (fsuc fzero) (fsuc fzero) = refl

sub₃₆k₁t₁ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))
sub₃₆k₁t₁ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₃₆ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₆ₗ1689 10 hyp₃₆ₚ11 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₃₆ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₆ₗ1688 10 hyp₃₆ₚ10 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1687 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1686 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1685 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1684 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1684 9 hyp₃₆ₗ1684 ≤-refl
                 , leaf 1 3 A₃₆ₗ1683 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1683 9 hyp₃₆ₗ1683 ≤-refl
                 , leaf 1 3 A₃₆ₗ1682 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1682 9 hyp₃₆ₗ1682 ≤-refl
                 , leaf 1 3 A₃₆ₗ1681 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1681 9 hyp₃₆ₗ1681 ≤-refl
                 , leaf 1 3 A₃₆ₗ1680 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1680 9 hyp₃₆ₗ1680 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1679 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1677 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1676 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1675 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1675 9 hyp₃₆ₗ1675 ≤-refl
              , leaf 1 3 A₃₆ₗ1674 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1674 9 hyp₃₆ₗ1674 ≤-refl
              , leaf 1 3 A₃₆ₗ1673 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1673 9 hyp₃₆ₗ1673 ≤-refl
              , leaf 1 3 A₃₆ₗ1672 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1672 9 hyp₃₆ₗ1672 ≤-refl
              , leaf 1 3 A₃₆ₗ1671 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1671 9 hyp₃₆ₗ1671 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1670 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1669 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1668 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1667 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1666 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1665 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1665 9 hyp₃₆ₗ1665 ≤-refl
              , leaf 1 3 A₃₆ₗ1664 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1664 9 hyp₃₆ₗ1664 ≤-refl
              , leaf 1 3 A₃₆ₗ1663 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1663 9 hyp₃₆ₗ1663 ≤-refl
              , leaf 1 3 A₃₆ₗ1662 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1662 9 hyp₃₆ₗ1662 ≤-refl
              , leaf 1 3 A₃₆ₗ1661 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1661 9 hyp₃₆ₗ1661 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1660 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1658 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1657 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1656 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1655 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1655 9 hyp₃₆ₗ1655 ≤-refl
              , leaf 1 3 A₃₆ₗ1654 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1654 9 hyp₃₆ₗ1654 ≤-refl
              , leaf 1 3 A₃₆ₗ1653 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1653 9 hyp₃₆ₗ1653 ≤-refl
              , leaf 1 3 A₃₆ₗ1652 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1652 9 hyp₃₆ₗ1652 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1650 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1649 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1647 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1647 9 hyp₃₆ₗ1647 ≤-refl
           , leaf 1 3 A₃₆ₗ1646 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1646 9 hyp₃₆ₗ1646 ≤-refl
           , leaf 1 3 A₃₆ₗ1645 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1645 9 hyp₃₆ₗ1645 ≤-refl
           , leaf 1 3 A₃₆ₗ1644 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1644 9 hyp₃₆ₗ1644 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1643 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1642 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1641 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1640 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1639 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1638 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1637 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1637 9 hyp₃₆ₗ1637 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1636 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1635 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₃₆ₗ1634 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1634 9 hyp₃₆ₗ1634 ≤-refl
                    , leaf 1 3 A₃₆ₗ1633 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1633 9 hyp₃₆ₗ1633 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1632 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1631 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1630 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1629 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₆ₗ1628 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1628 9 hyp₃₆ₗ1628 ≤-refl
                 , leaf 1 3 A₃₆ₗ1627 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1627 9 hyp₃₆ₗ1627 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1626 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1624 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1622 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1621 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1621 9 hyp₃₆ₗ1621 ≤-refl
                 , leaf 1 3 A₃₆ₗ1620 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1620 9 hyp₃₆ₗ1620 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1617 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1615 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1615 9 hyp₃₆ₗ1615 ≤-refl
              , leaf 1 3 A₃₆ₗ1614 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1614 9 hyp₃₆ₗ1614 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1613 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1612 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1610 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1609 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1609 9 hyp₃₆ₗ1609 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1608 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1607 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1606 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1606 9 hyp₃₆ₗ1606 ≤-refl
                 , leaf 1 3 A₃₆ₗ1605 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1605 9 hyp₃₆ₗ1605 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1604 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1603 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1602 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1600 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1600 9 hyp₃₆ₗ1600 ≤-refl
              , leaf 1 3 A₃₆ₗ1599 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1599 9 hyp₃₆ₗ1599 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1598 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1597 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1596 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1595 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1594 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1593 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1593 9 hyp₃₆ₗ1593 ≤-refl
              , leaf 1 3 A₃₆ₗ1592 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1592 9 hyp₃₆ₗ1592 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1591 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1590 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1589 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1587 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1587 9 hyp₃₆ₗ1587 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1586 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1585 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1584 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1583 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1582 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1578 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1577 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1576 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1576 9 hyp₃₆ₗ1576 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1575 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1574 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1573 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1573 9 hyp₃₆ₗ1573 ≤-refl
                 , leaf 1 3 A₃₆ₗ1572 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1572 9 hyp₃₆ₗ1572 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1570 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1568 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1567 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1567 9 hyp₃₆ₗ1567 ≤-refl
              , leaf 1 3 A₃₆ₗ1566 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1566 9 hyp₃₆ₗ1566 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1565 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1564 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1563 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1561 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1560 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1560 9 hyp₃₆ₗ1560 ≤-refl
              , leaf 1 3 A₃₆ₗ1559 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1559 9 hyp₃₆ₗ1559 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1558 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1556 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1554 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1553 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1553 9 hyp₃₆ₗ1553 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1552 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1551 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1548 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1548 9 hyp₃₆ₗ1548 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1545 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1544 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1543 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1542 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1541 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1540 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1540 9 hyp₃₆ₗ1540 ≤-refl
                 , leaf 1 3 A₃₆ₗ1539 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1539 9 hyp₃₆ₗ1539 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1537 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1536 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1535 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1534 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1534 9 hyp₃₆ₗ1534 ≤-refl
              , leaf 1 3 A₃₆ₗ1533 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1533 9 hyp₃₆ₗ1533 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1531 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1528 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1527 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1527 9 hyp₃₆ₗ1527 ≤-refl
              , leaf 1 3 A₃₆ₗ1526 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1526 9 hyp₃₆ₗ1526 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1525 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1522 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1521 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1521 9 hyp₃₆ₗ1521 ≤-refl
           , leaf 1 3 A₃₆ₗ1520 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1520 9 hyp₃₆ₗ1520 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1519 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1514 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1513 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1513 9 hyp₃₆ₗ1513 ≤-refl
              , leaf 1 3 A₃₆ₗ1512 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1512 9 hyp₃₆ₗ1512 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1508 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1507 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1506 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1506 9 hyp₃₆ₗ1506 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1501 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1501 9 hyp₃₆ₗ1501 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1498 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1496 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1495 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1495 9 hyp₃₆ₗ1495 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1494 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1492 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1486 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1485 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1484 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1483 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1482 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1478 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1475 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1472 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1471 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1470 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1466 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1465 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1464 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1463 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1463 9 hyp₃₆ₗ1463 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1462 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1461 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1461 9 hyp₃₆ₗ1461 ≤-refl
                 , leaf 1 3 A₃₆ₗ1460 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1460 9 hyp₃₆ₗ1460 ≤-refl
                 , leaf 1 3 A₃₆ₗ1459 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1459 9 hyp₃₆ₗ1459 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1457 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1455 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1454 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1454 9 hyp₃₆ₗ1454 ≤-refl
              , leaf 1 3 A₃₆ₗ1453 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1453 9 hyp₃₆ₗ1453 ≤-refl
              , leaf 1 3 A₃₆ₗ1452 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1452 9 hyp₃₆ₗ1452 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1451 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1447 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1445 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1445 9 hyp₃₆ₗ1445 ≤-refl
                 , leaf 1 3 A₃₆ₗ1444 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1444 9 hyp₃₆ₗ1444 ≤-refl
                 , leaf 1 3 A₃₆ₗ1443 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1443 9 hyp₃₆ₗ1443 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1438 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1438 9 hyp₃₆ₗ1438 ≤-refl
              , leaf 1 3 A₃₆ₗ1437 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1437 9 hyp₃₆ₗ1437 ≤-refl
              , leaf 1 3 A₃₆ₗ1436 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1436 9 hyp₃₆ₗ1436 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1435 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1434 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1433 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1432 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1431 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1430 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1430 9 hyp₃₆ₗ1430 ≤-refl
              , leaf 1 3 A₃₆ₗ1429 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1429 9 hyp₃₆ₗ1429 ≤-refl
              , leaf 1 3 A₃₆ₗ1428 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1428 9 hyp₃₆ₗ1428 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1425 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1424 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1423 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1423 9 hyp₃₆ₗ1423 ≤-refl
           , leaf 1 3 A₃₆ₗ1422 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1422 9 hyp₃₆ₗ1422 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1421 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1419 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1418 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1417 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1415 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1414 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1413 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1412 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1411 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1411 9 hyp₃₆ₗ1411 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1410 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1409 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1409 9 hyp₃₆ₗ1409 ≤-refl
              , leaf 1 3 A₃₆ₗ1408 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1408 9 hyp₃₆ₗ1408 ≤-refl
              , leaf 1 3 A₃₆ₗ1407 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1407 9 hyp₃₆ₗ1407 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1406 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1405 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1404 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1403 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1402 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1402 9 hyp₃₆ₗ1402 ≤-refl
           , leaf 1 3 A₃₆ₗ1401 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1401 9 hyp₃₆ₗ1401 ≤-refl
           , leaf 1 3 A₃₆ₗ1400 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1400 9 hyp₃₆ₗ1400 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1398 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1397 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1395 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1394 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1393 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1393 9 hyp₃₆ₗ1393 ≤-refl
              , leaf 1 3 A₃₆ₗ1392 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1392 9 hyp₃₆ₗ1392 ≤-refl
              , leaf 1 3 A₃₆ₗ1391 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1391 9 hyp₃₆ₗ1391 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1390 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1389 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1388 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1387 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1386 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1386 9 hyp₃₆ₗ1386 ≤-refl
           , leaf 1 3 A₃₆ₗ1385 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1385 9 hyp₃₆ₗ1385 ≤-refl
           , leaf 1 3 A₃₆ₗ1384 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1384 9 hyp₃₆ₗ1384 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1382 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1381 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1379 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1378 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1378 9 hyp₃₆ₗ1378 ≤-refl
           , leaf 1 3 A₃₆ₗ1377 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1377 9 hyp₃₆ₗ1377 ≤-refl
           , leaf 1 3 A₃₆ₗ1376 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1376 9 hyp₃₆ₗ1376 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1375 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1371 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1371 9 hyp₃₆ₗ1371 ≤-refl
        , leaf 1 3 A₃₆ₗ1370 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1370 9 hyp₃₆ₗ1370 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1369 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1366 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1363 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1362 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1361 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1360 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1359 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1358 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1358 9 hyp₃₆ₗ1358 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1357 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1355 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1355 9 hyp₃₆ₗ1355 ≤-refl
                 , leaf 1 3 A₃₆ₗ1354 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1354 9 hyp₃₆ₗ1354 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1353 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1349 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1349 9 hyp₃₆ₗ1349 ≤-refl
              , leaf 1 3 A₃₆ₗ1348 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1348 9 hyp₃₆ₗ1348 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1347 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1346 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1343 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1342 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1342 9 hyp₃₆ₗ1342 ≤-refl
              , leaf 1 3 A₃₆ₗ1341 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1341 9 hyp₃₆ₗ1341 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1338 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1337 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1336 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1335 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1335 9 hyp₃₆ₗ1335 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1331 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1330 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1330 9 hyp₃₆ₗ1330 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1327 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1325 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1324 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1323 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ1322 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1322 9 hyp₃₆ₗ1322 ≤-refl
                 , leaf 1 3 A₃₆ₗ1321 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1321 9 hyp₃₆ₗ1321 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1320 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1319 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1318 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ1316 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1316 9 hyp₃₆ₗ1316 ≤-refl
              , leaf 1 3 A₃₆ₗ1315 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1315 9 hyp₃₆ₗ1315 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1313 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1310 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1309 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1309 9 hyp₃₆ₗ1309 ≤-refl
              , leaf 1 3 A₃₆ₗ1308 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1308 9 hyp₃₆ₗ1308 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1307 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1303 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1303 9 hyp₃₆ₗ1303 ≤-refl
           , leaf 1 3 A₃₆ₗ1302 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1302 9 hyp₃₆ₗ1302 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1299 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1298 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1297 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1296 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1295 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1295 9 hyp₃₆ₗ1295 ≤-refl
              , leaf 1 3 A₃₆ₗ1294 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1294 9 hyp₃₆ₗ1294 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1291 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1290 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1289 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1288 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1282 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1281 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1279 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1277 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1276 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1272 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1270 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1269 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1269 9 hyp₃₆ₗ1269 ≤-refl
           , leaf 1 3 A₃₆ₗ1268 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1268 9 hyp₃₆ₗ1268 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1267 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1264 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1262 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1259 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1258 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1257 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1256 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1255 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1254 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1253 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1252 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1249 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1248 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1247 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1246 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1244 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , leaf 1 3 A₃₆ₗ1243 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1243 9 hyp₃₆ₗ1243 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1241 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1240 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1240 9 hyp₃₆ₗ1240 ≤-refl
              , leaf 1 3 A₃₆ₗ1239 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1239 9 hyp₃₆ₗ1239 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1235 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1234 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1234 9 hyp₃₆ₗ1234 ≤-refl
           , leaf 1 3 A₃₆ₗ1233 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1233 9 hyp₃₆ₗ1233 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1228 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1227 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1227 9 hyp₃₆ₗ1227 ≤-refl
           , leaf 1 3 A₃₆ₗ1226 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1226 9 hyp₃₆ₗ1226 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1221 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1220 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1220 9 hyp₃₆ₗ1220 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1219 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1218 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1217 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1216 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1215 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1215 9 hyp₃₆ₗ1215 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1210 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1209 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1208 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1207 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1207 9 hyp₃₆ₗ1207 ≤-refl
              , leaf 1 3 A₃₆ₗ1206 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1206 9 hyp₃₆ₗ1206 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1205 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1201 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ1200 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1200 9 hyp₃₆ₗ1200 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1197 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ1195 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1195 9 hyp₃₆ₗ1195 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1193 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1192 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1191 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1190 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1189 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1189 9 hyp₃₆ₗ1189 ≤-refl
           , leaf 1 3 A₃₆ₗ1188 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1188 9 hyp₃₆ₗ1188 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1186 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1185 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1183 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1182 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1182 9 hyp₃₆ₗ1182 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1178 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ1177 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1177 9 hyp₃₆ₗ1177 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1172 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1171 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ1170 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1170 9 hyp₃₆ₗ1170 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1169 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1165 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1164 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1160 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1156 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1155 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1154 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1152 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1150 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1148 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1145 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1141 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , leaf 1 3 A₃₆ₗ1140 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ1140 9 hyp₃₆ₗ1140 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1139 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1136 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1131 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1130 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1129 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1126 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1123 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1121 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ1120 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1115 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

