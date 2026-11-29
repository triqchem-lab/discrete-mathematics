{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39Part1GF3
-- M55 重条目分册 39 的树的第 1 部分（531 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy39DataGF3; 主模块 TensorRankLeaves3Heavy39GF3 把各部分接回去并给出 V₃₉-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39Part1GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₉; V₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39DataGF3

--------------------------------------------------------------------------------
-- 树的第 1 部分: 531 片叶子, 1 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (11), 531 片叶子
--   叶 791: 路径 (11, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ791 : Fin 3 → Fin 1
s₃₉ₗ791 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 792: 路径 (11, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ792 : Fin 3 → Fin 1
s₃₉ₗ792 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 793: 路径 (11, 1, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ793 : Fin 1 → Fin 3 → Trit
A₃₉ₗ793 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ793 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ793 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ793 fzero fzero = refl
orth₃₉ₗ793 fzero (fsuc fzero) = refl
orth₃₉ₗ793 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ793 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ793 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ793 = line-bound≡ B₃₉ A₃₉ₗ793 9 refl

--   叶 794: 路径 (11, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ794 : Fin 3 → Fin 1
s₃₉ₗ794 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 795: 路径 (11, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ795 : Fin 3 → Fin 1
s₃₉ₗ795 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 796: 路径 (11, 2, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ796 : Fin 1 → Fin 3 → Trit
A₃₉ₗ796 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ796 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ796 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ796 fzero fzero = refl
orth₃₉ₗ796 fzero (fsuc fzero) = refl
orth₃₉ₗ796 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ796 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ796 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ796 = line-bound≡ B₃₉ A₃₉ₗ796 9 refl

--   叶 797: 路径 (11, 2, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ797 : Fin 1 → Fin 3 → Trit
A₃₉ₗ797 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ797 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ797 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ797 fzero fzero = refl
orth₃₉ₗ797 fzero (fsuc fzero) = refl
orth₃₉ₗ797 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ797 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ797 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ797 = line-bound≡ B₃₉ A₃₉ₗ797 9 refl

--   叶 798: 路径 (11, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ798 : Fin 3 → Fin 1
s₃₉ₗ798 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 799: 路径 (11, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ799 : Fin 3 → Fin 1
s₃₉ₗ799 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 800: 路径 (11, 3, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ800 : Fin 1 → Fin 3 → Trit
A₃₉ₗ800 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ800 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ800 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ800 fzero fzero = refl
orth₃₉ₗ800 fzero (fsuc fzero) = refl
orth₃₉ₗ800 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ800 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ800 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ800 = line-bound≡ B₃₉ A₃₉ₗ800 9 refl

--   叶 801: 路径 (11, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ801 : Fin 3 → Fin 1
s₃₉ₗ801 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 802: 路径 (11, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ802 : Fin 3 → Fin 1
s₃₉ₗ802 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 803: 路径 (11, 3, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ803 : Fin 1 → Fin 3 → Trit
A₃₉ₗ803 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ803 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ803 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ803 fzero fzero = refl
orth₃₉ₗ803 fzero (fsuc fzero) = refl
orth₃₉ₗ803 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ803 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ803 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ803 = line-bound≡ B₃₉ A₃₉ₗ803 9 refl

--   叶 804: 路径 (11, 3, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ804 : Fin 1 → Fin 3 → Trit
A₃₉ₗ804 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ804 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ804 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ804 fzero fzero = refl
orth₃₉ₗ804 fzero (fsuc fzero) = refl
orth₃₉ₗ804 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ804 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ804 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ804 = line-bound≡ B₃₉ A₃₉ₗ804 9 refl

--   叶 805: 路径 (11, 3, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ805 : Fin 3 → Fin 1
s₃₉ₗ805 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 806: 路径 (11, 3, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ806 : Fin 3 → Fin 1
s₃₉ₗ806 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 807: 路径 (11, 3, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ807 : Fin 1 → Fin 3 → Trit
A₃₉ₗ807 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ807 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ807 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ807 fzero fzero = refl
orth₃₉ₗ807 fzero (fsuc fzero) = refl
orth₃₉ₗ807 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ807 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ807 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ807 = line-bound≡ B₃₉ A₃₉ₗ807 9 refl

--   叶 808: 路径 (11, 3, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ808 : Fin 3 → Fin 1
s₃₉ₗ808 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 809: 路径 (11, 3, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ809 : Fin 3 → Fin 1
s₃₉ₗ809 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 810: 路径 (11, 3, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ810 : Fin 1 → Fin 3 → Trit
A₃₉ₗ810 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ810 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ810 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ810 fzero fzero = refl
orth₃₉ₗ810 fzero (fsuc fzero) = refl
orth₃₉ₗ810 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ810 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ810 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ810 = line-bound≡ B₃₉ A₃₉ₗ810 9 refl

--   叶 811: 路径 (11, 3, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ811 : Fin 1 → Fin 3 → Trit
A₃₉ₗ811 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ811 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ811 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ811 fzero fzero = refl
orth₃₉ₗ811 fzero (fsuc fzero) = refl
orth₃₉ₗ811 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ811 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ811 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ811 = line-bound≡ B₃₉ A₃₉ₗ811 9 refl

--   叶 812: 路径 (11, 3, 3, 3), 选格 [1, 2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ812 : Fin 3 → Fin 1
s₃₉ₗ812 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 813: 路径 (11, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ813 : Fin 3 → Fin 1
s₃₉ₗ813 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 814: 路径 (11, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ814 : Fin 3 → Fin 1
s₃₉ₗ814 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 815: 路径 (11, 4, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ815 : Fin 1 → Fin 3 → Trit
A₃₉ₗ815 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ815 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ815 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ815 fzero fzero = refl
orth₃₉ₗ815 fzero (fsuc fzero) = refl
orth₃₉ₗ815 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ815 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ815 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ815 = line-bound≡ B₃₉ A₃₉ₗ815 9 refl

--   叶 816: 路径 (11, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ816 : Fin 3 → Fin 1
s₃₉ₗ816 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 817: 路径 (11, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ817 : Fin 3 → Fin 1
s₃₉ₗ817 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 818: 路径 (11, 4, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ818 : Fin 1 → Fin 3 → Trit
A₃₉ₗ818 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ818 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ818 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ818 fzero fzero = refl
orth₃₉ₗ818 fzero (fsuc fzero) = refl
orth₃₉ₗ818 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ818 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ818 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ818 = line-bound≡ B₃₉ A₃₉ₗ818 9 refl

--   叶 819: 路径 (11, 4, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ819 : Fin 1 → Fin 3 → Trit
A₃₉ₗ819 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ819 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ819 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ819 fzero fzero = refl
orth₃₉ₗ819 fzero (fsuc fzero) = refl
orth₃₉ₗ819 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ819 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ819 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ819 = line-bound≡ B₃₉ A₃₉ₗ819 9 refl

--   叶 820: 路径 (11, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ820 : Fin 3 → Fin 1
s₃₉ₗ820 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 821: 路径 (11, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ821 : Fin 3 → Fin 1
s₃₉ₗ821 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 822: 路径 (11, 4, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ822 : Fin 1 → Fin 3 → Trit
A₃₉ₗ822 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ822 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ822 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ822 fzero fzero = refl
orth₃₉ₗ822 fzero (fsuc fzero) = refl
orth₃₉ₗ822 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ822 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ822 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ822 = line-bound≡ B₃₉ A₃₉ₗ822 9 refl

--   叶 823: 路径 (11, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ823 : Fin 3 → Fin 1
s₃₉ₗ823 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 824: 路径 (11, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ824 : Fin 3 → Fin 1
s₃₉ₗ824 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 825: 路径 (11, 4, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ825 : Fin 1 → Fin 3 → Trit
A₃₉ₗ825 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ825 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ825 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ825 fzero fzero = refl
orth₃₉ₗ825 fzero (fsuc fzero) = refl
orth₃₉ₗ825 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ825 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ825 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ825 = line-bound≡ B₃₉ A₃₉ₗ825 9 refl

--   叶 826: 路径 (11, 4, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ826 : Fin 1 → Fin 3 → Trit
A₃₉ₗ826 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ826 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ826 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ826 fzero fzero = refl
orth₃₉ₗ826 fzero (fsuc fzero) = refl
orth₃₉ₗ826 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ826 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ826 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ826 = line-bound≡ B₃₉ A₃₉ₗ826 9 refl

--   叶 827: 路径 (11, 4, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ827 : Fin 3 → Fin 1
s₃₉ₗ827 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 828: 路径 (11, 4, 3, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ828 : Fin 3 → Fin 1
s₃₉ₗ828 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 829: 路径 (11, 4, 3, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ829 : Fin 1 → Fin 3 → Trit
A₃₉ₗ829 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ829 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ829 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ829 fzero fzero = refl
orth₃₉ₗ829 fzero (fsuc fzero) = refl
orth₃₉ₗ829 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ829 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ829 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ829 = line-bound≡ B₃₉ A₃₉ₗ829 9 refl

--   叶 830: 路径 (11, 4, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ830 : Fin 3 → Fin 1
s₃₉ₗ830 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 831: 路径 (11, 4, 3, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ831 : Fin 3 → Fin 1
s₃₉ₗ831 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 832: 路径 (11, 4, 3, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ832 : Fin 1 → Fin 3 → Trit
A₃₉ₗ832 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ832 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ832 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ832 fzero fzero = refl
orth₃₉ₗ832 fzero (fsuc fzero) = refl
orth₃₉ₗ832 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ832 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ832 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ832 = line-bound≡ B₃₉ A₃₉ₗ832 9 refl

--   叶 833: 路径 (11, 4, 3, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ833 : Fin 1 → Fin 3 → Trit
A₃₉ₗ833 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ833 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ833 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ833 fzero fzero = refl
orth₃₉ₗ833 fzero (fsuc fzero) = refl
orth₃₉ₗ833 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ833 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ833 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ833 = line-bound≡ B₃₉ A₃₉ₗ833 9 refl

--   叶 834: 路径 (11, 4, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ834 : Fin 3 → Fin 1
s₃₉ₗ834 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 835: 路径 (11, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ835 : Fin 3 → Fin 1
s₃₉ₗ835 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 836: 路径 (11, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ836 : Fin 3 → Fin 1
s₃₉ₗ836 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 837: 路径 (11, 4, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ837 : Fin 1 → Fin 3 → Trit
A₃₉ₗ837 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ837 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ837 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ837 fzero fzero = refl
orth₃₉ₗ837 fzero (fsuc fzero) = refl
orth₃₉ₗ837 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ837 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ837 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ837 = line-bound≡ B₃₉ A₃₉ₗ837 9 refl

--   叶 838: 路径 (11, 4, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ838 : Fin 3 → Fin 1
s₃₉ₗ838 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 839: 路径 (11, 4, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ839 : Fin 3 → Fin 1
s₃₉ₗ839 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 840: 路径 (11, 4, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ840 : Fin 1 → Fin 3 → Trit
A₃₉ₗ840 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ840 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ840 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ840 fzero fzero = refl
orth₃₉ₗ840 fzero (fsuc fzero) = refl
orth₃₉ₗ840 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ840 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ840 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ840 = line-bound≡ B₃₉ A₃₉ₗ840 9 refl

--   叶 841: 路径 (11, 4, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ841 : Fin 1 → Fin 3 → Trit
A₃₉ₗ841 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ841 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ841 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ841 fzero fzero = refl
orth₃₉ₗ841 fzero (fsuc fzero) = refl
orth₃₉ₗ841 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ841 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ841 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ841 = line-bound≡ B₃₉ A₃₉ₗ841 9 refl

--   叶 842: 路径 (11, 4, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ842 : Fin 3 → Fin 1
s₃₉ₗ842 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 843: 路径 (11, 4, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ843 : Fin 3 → Fin 1
s₃₉ₗ843 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 844: 路径 (11, 4, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ844 : Fin 1 → Fin 3 → Trit
A₃₉ₗ844 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ844 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ844 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ844 fzero fzero = refl
orth₃₉ₗ844 fzero (fsuc fzero) = refl
orth₃₉ₗ844 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ844 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ844 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ844 = line-bound≡ B₃₉ A₃₉ₗ844 9 refl

--   叶 845: 路径 (11, 4, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ845 : Fin 3 → Fin 1
s₃₉ₗ845 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 846: 路径 (11, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ846 : Fin 3 → Fin 1
s₃₉ₗ846 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 847: 路径 (11, 4, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ847 : Fin 1 → Fin 3 → Trit
A₃₉ₗ847 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ847 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ847 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ847 fzero fzero = refl
orth₃₉ₗ847 fzero (fsuc fzero) = refl
orth₃₉ₗ847 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ847 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ847 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ847 = line-bound≡ B₃₉ A₃₉ₗ847 9 refl

--   叶 848: 路径 (11, 4, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ848 : Fin 1 → Fin 3 → Trit
A₃₉ₗ848 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ848 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ848 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ848 fzero fzero = refl
orth₃₉ₗ848 fzero (fsuc fzero) = refl
orth₃₉ₗ848 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ848 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ848 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ848 = line-bound≡ B₃₉ A₃₉ₗ848 9 refl

--   叶 849: 路径 (11, 4, 4, 3, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ849 : Fin 3 → Fin 1
s₃₉ₗ849 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 850: 路径 (11, 4, 4, 3, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ850 : Fin 3 → Fin 1
s₃₉ₗ850 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 851: 路径 (11, 4, 4, 3, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ851 : Fin 1 → Fin 3 → Trit
A₃₉ₗ851 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ851 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ851 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ851 fzero fzero = refl
orth₃₉ₗ851 fzero (fsuc fzero) = refl
orth₃₉ₗ851 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ851 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ851 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ851 = line-bound≡ B₃₉ A₃₉ₗ851 9 refl

--   叶 852: 路径 (11, 4, 4, 3, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ852 : Fin 3 → Fin 1
s₃₉ₗ852 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 853: 路径 (11, 4, 4, 3, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ853 : Fin 3 → Fin 1
s₃₉ₗ853 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 854: 路径 (11, 4, 4, 3, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ854 : Fin 1 → Fin 3 → Trit
A₃₉ₗ854 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ854 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ854 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ854 fzero fzero = refl
orth₃₉ₗ854 fzero (fsuc fzero) = refl
orth₃₉ₗ854 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ854 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ854 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ854 = line-bound≡ B₃₉ A₃₉ₗ854 9 refl

--   叶 855: 路径 (11, 4, 4, 3, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ855 : Fin 1 → Fin 3 → Trit
A₃₉ₗ855 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ855 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ855 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ855 fzero fzero = refl
orth₃₉ₗ855 fzero (fsuc fzero) = refl
orth₃₉ₗ855 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ855 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ855 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ855 = line-bound≡ B₃₉ A₃₉ₗ855 9 refl

--   叶 856: 路径 (11, 4, 4, 3, 3, 3), 选格 [3, 4, 5], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ856 : Fin 3 → Fin 1
s₃₉ₗ856 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 857: 路径 (11, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ857 : Fin 3 → Fin 1
s₃₉ₗ857 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 858: 路径 (11, 5), 选格 [1], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ858 : Fin 1 → Fin 1
s₃₉ₗ858 = (λ { fzero → fzero })

--   叶 859: 路径 (11, 6), 选格 [1], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ859 : Fin 1 → Fin 1
s₃₉ₗ859 = (λ { fzero → fzero })

--   叶 860: 路径 (11, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ860 : Fin 3 → Fin 1
s₃₉ₗ860 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 861: 路径 (11, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ861 : Fin 3 → Fin 1
s₃₉ₗ861 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 862: 路径 (11, 7, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ862 : Fin 1 → Fin 3 → Trit
A₃₉ₗ862 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ862 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ862 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ862 fzero fzero = refl
orth₃₉ₗ862 fzero (fsuc fzero) = refl
orth₃₉ₗ862 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ862 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ862 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ862 = line-bound≡ B₃₉ A₃₉ₗ862 9 refl

--   叶 863: 路径 (11, 7, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ863 : Fin 1 → Fin 3 → Trit
A₃₉ₗ863 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ863 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ863 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ863 fzero fzero = refl
orth₃₉ₗ863 fzero (fsuc fzero) = refl
orth₃₉ₗ863 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ863 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ863 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ863 = line-bound≡ B₃₉ A₃₉ₗ863 9 refl

--   叶 864: 路径 (11, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ864 : Fin 3 → Fin 1
s₃₉ₗ864 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 865: 路径 (11, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ865 : Fin 3 → Fin 1
s₃₉ₗ865 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 866: 路径 (11, 7, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ866 : Fin 1 → Fin 3 → Trit
A₃₉ₗ866 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ866 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ866 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ866 fzero fzero = refl
orth₃₉ₗ866 fzero (fsuc fzero) = refl
orth₃₉ₗ866 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ866 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ866 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ866 = line-bound≡ B₃₉ A₃₉ₗ866 9 refl

--   叶 867: 路径 (11, 7, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ867 : Fin 1 → Fin 3 → Trit
A₃₉ₗ867 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ867 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ867 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ867 fzero fzero = refl
orth₃₉ₗ867 fzero (fsuc fzero) = refl
orth₃₉ₗ867 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ867 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ867 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ867 = line-bound≡ B₃₉ A₃₉ₗ867 9 refl

--   叶 868: 路径 (11, 7, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ868 : Fin 1 → Fin 3 → Trit
A₃₉ₗ868 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ868 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ868 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ868 fzero fzero = refl
orth₃₉ₗ868 fzero (fsuc fzero) = refl
orth₃₉ₗ868 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ868 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ868 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ868 = line-bound≡ B₃₉ A₃₉ₗ868 9 refl

--   叶 869: 路径 (11, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ869 : Fin 3 → Fin 1
s₃₉ₗ869 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 870: 路径 (11, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ870 : Fin 3 → Fin 1
s₃₉ₗ870 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 871: 路径 (11, 7, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ871 : Fin 1 → Fin 3 → Trit
A₃₉ₗ871 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ871 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ871 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ871 fzero fzero = refl
orth₃₉ₗ871 fzero (fsuc fzero) = refl
orth₃₉ₗ871 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ871 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ871 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ871 = line-bound≡ B₃₉ A₃₉ₗ871 9 refl

--   叶 872: 路径 (11, 7, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ872 : Fin 1 → Fin 3 → Trit
A₃₉ₗ872 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ872 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ872 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ872 fzero fzero = refl
orth₃₉ₗ872 fzero (fsuc fzero) = refl
orth₃₉ₗ872 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ872 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ872 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ872 = line-bound≡ B₃₉ A₃₉ₗ872 9 refl

--   叶 873: 路径 (11, 7, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ873 : Fin 3 → Fin 1
s₃₉ₗ873 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 874: 路径 (11, 7, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ874 : Fin 3 → Fin 1
s₃₉ₗ874 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 875: 路径 (11, 7, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ875 : Fin 1 → Fin 3 → Trit
A₃₉ₗ875 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ875 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ875 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ875 fzero fzero = refl
orth₃₉ₗ875 fzero (fsuc fzero) = refl
orth₃₉ₗ875 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ875 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ875 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ875 = line-bound≡ B₃₉ A₃₉ₗ875 9 refl

--   叶 876: 路径 (11, 7, 4, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ876 : Fin 1 → Fin 3 → Trit
A₃₉ₗ876 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ876 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ876 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ876 fzero fzero = refl
orth₃₉ₗ876 fzero (fsuc fzero) = refl
orth₃₉ₗ876 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ876 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ876 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ876 = line-bound≡ B₃₉ A₃₉ₗ876 9 refl

--   叶 877: 路径 (11, 7, 4, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ877 : Fin 1 → Fin 3 → Trit
A₃₉ₗ877 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ877 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ877 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ877 fzero fzero = refl
orth₃₉ₗ877 fzero (fsuc fzero) = refl
orth₃₉ₗ877 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ877 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ877 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ877 = line-bound≡ B₃₉ A₃₉ₗ877 9 refl

--   叶 878: 路径 (11, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ878 : Fin 3 → Fin 1
s₃₉ₗ878 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 879: 路径 (11, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ879 : Fin 3 → Fin 1
s₃₉ₗ879 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 880: 路径 (11, 7, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ880 : Fin 1 → Fin 3 → Trit
A₃₉ₗ880 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ880 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ880 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ880 fzero fzero = refl
orth₃₉ₗ880 fzero (fsuc fzero) = refl
orth₃₉ₗ880 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ880 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ880 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ880 = line-bound≡ B₃₉ A₃₉ₗ880 9 refl

--   叶 881: 路径 (11, 7, 4, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ881 : Fin 1 → Fin 3 → Trit
A₃₉ₗ881 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ881 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ881 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ881 fzero fzero = refl
orth₃₉ₗ881 fzero (fsuc fzero) = refl
orth₃₉ₗ881 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ881 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ881 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ881 = line-bound≡ B₃₉ A₃₉ₗ881 9 refl

--   叶 882: 路径 (11, 7, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ882 : Fin 3 → Fin 1
s₃₉ₗ882 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 883: 路径 (11, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ883 : Fin 3 → Fin 1
s₃₉ₗ883 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 884: 路径 (11, 7, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ884 : Fin 1 → Fin 3 → Trit
A₃₉ₗ884 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ884 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ884 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ884 fzero fzero = refl
orth₃₉ₗ884 fzero (fsuc fzero) = refl
orth₃₉ₗ884 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ884 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ884 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ884 = line-bound≡ B₃₉ A₃₉ₗ884 9 refl

--   叶 885: 路径 (11, 7, 4, 4, 3, 2), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ885 : Fin 1 → Fin 3 → Trit
A₃₉ₗ885 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ885 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ885 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ885 fzero fzero = refl
orth₃₉ₗ885 fzero (fsuc fzero) = refl
orth₃₉ₗ885 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ885 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ885 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ885 = line-bound≡ B₃₉ A₃₉ₗ885 9 refl

--   叶 886: 路径 (11, 7, 4, 4, 3, 3), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ886 : Fin 1 → Fin 3 → Trit
A₃₉ₗ886 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ886 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ886 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ886 fzero fzero = refl
orth₃₉ₗ886 fzero (fsuc fzero) = refl
orth₃₉ₗ886 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ886 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ886 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ886 = line-bound≡ B₃₉ A₃₉ₗ886 9 refl

--   叶 887: 路径 (11, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ887 : Fin 3 → Fin 1
s₃₉ₗ887 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 888: 路径 (11, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ888 : Fin 1 → Fin 1
s₃₉ₗ888 = (λ { fzero → fzero })

--   叶 889: 路径 (11, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ889 : Fin 1 → Fin 1
s₃₉ₗ889 = (λ { fzero → fzero })

--   叶 890: 路径 (11, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ890 : Fin 2 → Fin 1
s₃₉ₗ890 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 891: 路径 (11, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ891 : Fin 3 → Fin 1
s₃₉ₗ891 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 892: 路径 (11, 8, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ892 : Fin 1 → Fin 3 → Trit
A₃₉ₗ892 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ892 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ892 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ892 fzero fzero = refl
orth₃₉ₗ892 fzero (fsuc fzero) = refl
orth₃₉ₗ892 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ892 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ892 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ892 = line-bound≡ B₃₉ A₃₉ₗ892 9 refl

--   叶 893: 路径 (11, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ893 : Fin 3 → Fin 1
s₃₉ₗ893 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 894: 路径 (11, 8, 2, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ894 : Fin 1 → Fin 3 → Trit
A₃₉ₗ894 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ894 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ894 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ894 fzero fzero = refl
orth₃₉ₗ894 fzero (fsuc fzero) = refl
orth₃₉ₗ894 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ894 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ894 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ894 = line-bound≡ B₃₉ A₃₉ₗ894 9 refl

--   叶 895: 路径 (11, 8, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ895 : Fin 1 → Fin 3 → Trit
A₃₉ₗ895 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ895 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ895 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ895 fzero fzero = refl
orth₃₉ₗ895 fzero (fsuc fzero) = refl
orth₃₉ₗ895 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ895 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ895 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ895 = line-bound≡ B₃₉ A₃₉ₗ895 9 refl

--   叶 896: 路径 (11, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ896 : Fin 3 → Fin 1
s₃₉ₗ896 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 897: 路径 (11, 8, 3, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ897 : Fin 1 → Fin 3 → Trit
A₃₉ₗ897 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ897 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ897 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ897 fzero fzero = refl
orth₃₉ₗ897 fzero (fsuc fzero) = refl
orth₃₉ₗ897 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ897 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ897 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ897 = line-bound≡ B₃₉ A₃₉ₗ897 9 refl

--   叶 898: 路径 (11, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ898 : Fin 3 → Fin 1
s₃₉ₗ898 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 899: 路径 (11, 8, 3, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ899 : Fin 1 → Fin 3 → Trit
A₃₉ₗ899 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ899 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ899 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ899 fzero fzero = refl
orth₃₉ₗ899 fzero (fsuc fzero) = refl
orth₃₉ₗ899 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ899 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ899 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ899 = line-bound≡ B₃₉ A₃₉ₗ899 9 refl

--   叶 900: 路径 (11, 8, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ900 : Fin 1 → Fin 3 → Trit
A₃₉ₗ900 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ900 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ900 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ900 fzero fzero = refl
orth₃₉ₗ900 fzero (fsuc fzero) = refl
orth₃₉ₗ900 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ900 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ900 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ900 = line-bound≡ B₃₉ A₃₉ₗ900 9 refl

--   叶 901: 路径 (11, 8, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ901 : Fin 1 → Fin 3 → Trit
A₃₉ₗ901 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ901 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ901 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ901 fzero fzero = refl
orth₃₉ₗ901 fzero (fsuc fzero) = refl
orth₃₉ₗ901 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ901 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ901 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ901 = line-bound≡ B₃₉ A₃₉ₗ901 9 refl

--   叶 902: 路径 (11, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ902 : Fin 3 → Fin 1
s₃₉ₗ902 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 903: 路径 (11, 8, 4, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ903 : Fin 1 → Fin 3 → Trit
A₃₉ₗ903 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ903 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ903 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ903 fzero fzero = refl
orth₃₉ₗ903 fzero (fsuc fzero) = refl
orth₃₉ₗ903 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ903 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ903 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ903 = line-bound≡ B₃₉ A₃₉ₗ903 9 refl

--   叶 904: 路径 (11, 8, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ904 : Fin 3 → Fin 1
s₃₉ₗ904 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 905: 路径 (11, 8, 4, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ905 : Fin 1 → Fin 3 → Trit
A₃₉ₗ905 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ905 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ905 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ905 fzero fzero = refl
orth₃₉ₗ905 fzero (fsuc fzero) = refl
orth₃₉ₗ905 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ905 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ905 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ905 = line-bound≡ B₃₉ A₃₉ₗ905 9 refl

--   叶 906: 路径 (11, 8, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ906 : Fin 1 → Fin 3 → Trit
A₃₉ₗ906 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ906 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ906 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ906 fzero fzero = refl
orth₃₉ₗ906 fzero (fsuc fzero) = refl
orth₃₉ₗ906 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ906 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ906 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ906 = line-bound≡ B₃₉ A₃₉ₗ906 9 refl

--   叶 907: 路径 (11, 8, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ907 : Fin 3 → Fin 1
s₃₉ₗ907 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 908: 路径 (11, 8, 4, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ908 : Fin 1 → Fin 3 → Trit
A₃₉ₗ908 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ908 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ908 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ908 fzero fzero = refl
orth₃₉ₗ908 fzero (fsuc fzero) = refl
orth₃₉ₗ908 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ908 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ908 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ908 = line-bound≡ B₃₉ A₃₉ₗ908 9 refl

--   叶 909: 路径 (11, 8, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ909 : Fin 3 → Fin 1
s₃₉ₗ909 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 910: 路径 (11, 8, 4, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ910 : Fin 1 → Fin 3 → Trit
A₃₉ₗ910 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ910 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ910 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ910 fzero fzero = refl
orth₃₉ₗ910 fzero (fsuc fzero) = refl
orth₃₉ₗ910 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ910 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ910 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ910 = line-bound≡ B₃₉ A₃₉ₗ910 9 refl

--   叶 911: 路径 (11, 8, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ911 : Fin 1 → Fin 3 → Trit
A₃₉ₗ911 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ911 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ911 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ911 fzero fzero = refl
orth₃₉ₗ911 fzero (fsuc fzero) = refl
orth₃₉ₗ911 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ911 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ911 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ911 = line-bound≡ B₃₉ A₃₉ₗ911 9 refl

--   叶 912: 路径 (11, 8, 4, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ912 : Fin 1 → Fin 3 → Trit
A₃₉ₗ912 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ912 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ912 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ912 fzero fzero = refl
orth₃₉ₗ912 fzero (fsuc fzero) = refl
orth₃₉ₗ912 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ912 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ912 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ912 = line-bound≡ B₃₉ A₃₉ₗ912 9 refl

--   叶 913: 路径 (11, 8, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ913 : Fin 3 → Fin 1
s₃₉ₗ913 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 914: 路径 (11, 8, 4, 4, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ914 : Fin 1 → Fin 3 → Trit
A₃₉ₗ914 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ914 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ914 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ914 fzero fzero = refl
orth₃₉ₗ914 fzero (fsuc fzero) = refl
orth₃₉ₗ914 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ914 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ914 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ914 = line-bound≡ B₃₉ A₃₉ₗ914 9 refl

--   叶 915: 路径 (11, 8, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ915 : Fin 3 → Fin 1
s₃₉ₗ915 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 916: 路径 (11, 8, 4, 4, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ916 : Fin 1 → Fin 3 → Trit
A₃₉ₗ916 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ916 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ916 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ916 fzero fzero = refl
orth₃₉ₗ916 fzero (fsuc fzero) = refl
orth₃₉ₗ916 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ916 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ916 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ916 = line-bound≡ B₃₉ A₃₉ₗ916 9 refl

--   叶 917: 路径 (11, 8, 4, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ917 : Fin 1 → Fin 3 → Trit
A₃₉ₗ917 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ917 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ917 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ917 fzero fzero = refl
orth₃₉ₗ917 fzero (fsuc fzero) = refl
orth₃₉ₗ917 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ917 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ917 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ917 = line-bound≡ B₃₉ A₃₉ₗ917 9 refl

--   叶 918: 路径 (11, 8, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ918 : Fin 3 → Fin 1
s₃₉ₗ918 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 919: 路径 (11, 8, 4, 4, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ919 : Fin 1 → Fin 3 → Trit
A₃₉ₗ919 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ919 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ919 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ919 fzero fzero = refl
orth₃₉ₗ919 fzero (fsuc fzero) = refl
orth₃₉ₗ919 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ919 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ919 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ919 = line-bound≡ B₃₉ A₃₉ₗ919 9 refl

--   叶 920: 路径 (11, 8, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ920 : Fin 3 → Fin 1
s₃₉ₗ920 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 921: 路径 (11, 8, 4, 4, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ921 : Fin 1 → Fin 3 → Trit
A₃₉ₗ921 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ921 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ921 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ921 fzero fzero = refl
orth₃₉ₗ921 fzero (fsuc fzero) = refl
orth₃₉ₗ921 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ921 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ921 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ921 = line-bound≡ B₃₉ A₃₉ₗ921 9 refl

--   叶 922: 路径 (11, 8, 4, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ922 : Fin 1 → Fin 3 → Trit
A₃₉ₗ922 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ922 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ922 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ922 fzero fzero = refl
orth₃₉ₗ922 fzero (fsuc fzero) = refl
orth₃₉ₗ922 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ922 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ922 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ922 = line-bound≡ B₃₉ A₃₉ₗ922 9 refl

--   叶 923: 路径 (11, 8, 4, 4, 3, 3), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ923 : Fin 1 → Fin 3 → Trit
A₃₉ₗ923 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ923 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ923 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ923 fzero fzero = refl
orth₃₉ₗ923 fzero (fsuc fzero) = refl
orth₃₉ₗ923 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ923 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ923 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ923 = line-bound≡ B₃₉ A₃₉ₗ923 9 refl

--   叶 924: 路径 (11, 8, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ924 : Fin 3 → Fin 1
s₃₉ₗ924 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 925: 路径 (11, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ925 : Fin 1 → Fin 1
s₃₉ₗ925 = (λ { fzero → fzero })

--   叶 926: 路径 (11, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ926 : Fin 1 → Fin 1
s₃₉ₗ926 = (λ { fzero → fzero })

--   叶 927: 路径 (11, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ927 : Fin 3 → Fin 1
s₃₉ₗ927 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 928: 路径 (11, 8, 7, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ928 : Fin 1 → Fin 3 → Trit
A₃₉ₗ928 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ928 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ928 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ928 fzero fzero = refl
orth₃₉ₗ928 fzero (fsuc fzero) = refl
orth₃₉ₗ928 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ928 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ928 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ928 = line-bound≡ B₃₉ A₃₉ₗ928 9 refl

--   叶 929: 路径 (11, 8, 7, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ929 : Fin 1 → Fin 3 → Trit
A₃₉ₗ929 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ929 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ929 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ929 fzero fzero = refl
orth₃₉ₗ929 fzero (fsuc fzero) = refl
orth₃₉ₗ929 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ929 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ929 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ929 = line-bound≡ B₃₉ A₃₉ₗ929 9 refl

--   叶 930: 路径 (11, 8, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ930 : Fin 3 → Fin 1
s₃₉ₗ930 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 931: 路径 (11, 8, 7, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ931 : Fin 1 → Fin 3 → Trit
A₃₉ₗ931 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ931 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ931 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ931 fzero fzero = refl
orth₃₉ₗ931 fzero (fsuc fzero) = refl
orth₃₉ₗ931 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ931 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ931 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ931 = line-bound≡ B₃₉ A₃₉ₗ931 9 refl

--   叶 932: 路径 (11, 8, 7, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ932 : Fin 1 → Fin 3 → Trit
A₃₉ₗ932 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ932 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ932 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ932 fzero fzero = refl
orth₃₉ₗ932 fzero (fsuc fzero) = refl
orth₃₉ₗ932 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ932 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ932 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ932 = line-bound≡ B₃₉ A₃₉ₗ932 9 refl

--   叶 933: 路径 (11, 8, 7, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ933 : Fin 1 → Fin 3 → Trit
A₃₉ₗ933 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ933 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ933 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ933 fzero fzero = refl
orth₃₉ₗ933 fzero (fsuc fzero) = refl
orth₃₉ₗ933 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ933 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ933 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ933 = line-bound≡ B₃₉ A₃₉ₗ933 9 refl

--   叶 934: 路径 (11, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ934 : Fin 3 → Fin 1
s₃₉ₗ934 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 935: 路径 (11, 8, 7, 4, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ935 : Fin 1 → Fin 3 → Trit
A₃₉ₗ935 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ935 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ935 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ935 fzero fzero = refl
orth₃₉ₗ935 fzero (fsuc fzero) = refl
orth₃₉ₗ935 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ935 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ935 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ935 = line-bound≡ B₃₉ A₃₉ₗ935 9 refl

--   叶 936: 路径 (11, 8, 7, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ936 : Fin 1 → Fin 3 → Trit
A₃₉ₗ936 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ936 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ936 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ936 fzero fzero = refl
orth₃₉ₗ936 fzero (fsuc fzero) = refl
orth₃₉ₗ936 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ936 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ936 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ936 = line-bound≡ B₃₉ A₃₉ₗ936 9 refl

--   叶 937: 路径 (11, 8, 7, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ937 : Fin 3 → Fin 1
s₃₉ₗ937 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 938: 路径 (11, 8, 7, 4, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ938 : Fin 1 → Fin 3 → Trit
A₃₉ₗ938 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ938 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ938 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ938 fzero fzero = refl
orth₃₉ₗ938 fzero (fsuc fzero) = refl
orth₃₉ₗ938 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ938 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ938 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ938 = line-bound≡ B₃₉ A₃₉ₗ938 9 refl

--   叶 939: 路径 (11, 8, 7, 4, 3, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ939 : Fin 1 → Fin 3 → Trit
A₃₉ₗ939 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ939 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ939 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ939 fzero fzero = refl
orth₃₉ₗ939 fzero (fsuc fzero) = refl
orth₃₉ₗ939 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ939 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ939 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ939 = line-bound≡ B₃₉ A₃₉ₗ939 9 refl

--   叶 940: 路径 (11, 8, 7, 4, 3, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ940 : Fin 1 → Fin 3 → Trit
A₃₉ₗ940 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ940 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ940 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ940 fzero fzero = refl
orth₃₉ₗ940 fzero (fsuc fzero) = refl
orth₃₉ₗ940 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ940 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ940 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ940 = line-bound≡ B₃₉ A₃₉ₗ940 9 refl

--   叶 941: 路径 (11, 8, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ941 : Fin 3 → Fin 1
s₃₉ₗ941 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 942: 路径 (11, 8, 7, 4, 4, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ942 : Fin 1 → Fin 3 → Trit
A₃₉ₗ942 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ942 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ942 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ942 fzero fzero = refl
orth₃₉ₗ942 fzero (fsuc fzero) = refl
orth₃₉ₗ942 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ942 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ942 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ942 = line-bound≡ B₃₉ A₃₉ₗ942 9 refl

--   叶 943: 路径 (11, 8, 7, 4, 4, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ943 : Fin 1 → Fin 3 → Trit
A₃₉ₗ943 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ943 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ943 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ943 fzero fzero = refl
orth₃₉ₗ943 fzero (fsuc fzero) = refl
orth₃₉ₗ943 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ943 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ943 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ943 = line-bound≡ B₃₉ A₃₉ₗ943 9 refl

--   叶 944: 路径 (11, 8, 7, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ944 : Fin 3 → Fin 1
s₃₉ₗ944 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 945: 路径 (11, 8, 7, 4, 4, 3, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ945 : Fin 1 → Fin 3 → Trit
A₃₉ₗ945 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ945 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ945 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ945 fzero fzero = refl
orth₃₉ₗ945 fzero (fsuc fzero) = refl
orth₃₉ₗ945 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ945 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ945 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ945 = line-bound≡ B₃₉ A₃₉ₗ945 9 refl

--   叶 946: 路径 (11, 8, 7, 4, 4, 3, 2), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ946 : Fin 1 → Fin 3 → Trit
A₃₉ₗ946 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ946 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ946 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ946 fzero fzero = refl
orth₃₉ₗ946 fzero (fsuc fzero) = refl
orth₃₉ₗ946 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ946 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ946 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ946 = line-bound≡ B₃₉ A₃₉ₗ946 9 refl

--   叶 947: 路径 (11, 8, 7, 4, 4, 3, 3), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ947 : Fin 1 → Fin 3 → Trit
A₃₉ₗ947 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ947 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ947 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ947 fzero fzero = refl
orth₃₉ₗ947 fzero (fsuc fzero) = refl
orth₃₉ₗ947 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ947 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ947 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ947 = line-bound≡ B₃₉ A₃₉ₗ947 9 refl

--   叶 948: 路径 (11, 8, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ948 : Fin 3 → Fin 1
s₃₉ₗ948 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 949: 路径 (11, 8, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ949 : Fin 1 → Fin 1
s₃₉ₗ949 = (λ { fzero → fzero })

--   叶 950: 路径 (11, 8, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ950 : Fin 1 → Fin 1
s₃₉ₗ950 = (λ { fzero → fzero })

--   叶 951: 路径 (11, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ951 : Fin 2 → Fin 1
s₃₉ₗ951 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 952: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ952 : Fin 2 → Fin 1
s₃₉ₗ952 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 953: 路径 (11, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ953 : Fin 3 → Fin 1
s₃₉ₗ953 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 954: 路径 (11, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ954 : Fin 3 → Fin 1
s₃₉ₗ954 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 955: 路径 (11, 9, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ955 : Fin 1 → Fin 3 → Trit
A₃₉ₗ955 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ955 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ955 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ955 fzero fzero = refl
orth₃₉ₗ955 fzero (fsuc fzero) = refl
orth₃₉ₗ955 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ955 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ955 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ955 = line-bound≡ B₃₉ A₃₉ₗ955 9 refl

--   叶 956: 路径 (11, 9, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ956 : Fin 3 → Fin 1
s₃₉ₗ956 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 957: 路径 (11, 9, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ957 : Fin 3 → Fin 1
s₃₉ₗ957 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 958: 路径 (11, 9, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ958 : Fin 1 → Fin 3 → Trit
A₃₉ₗ958 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ958 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ958 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ958 fzero fzero = refl
orth₃₉ₗ958 fzero (fsuc fzero) = refl
orth₃₉ₗ958 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ958 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ958 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ958 = line-bound≡ B₃₉ A₃₉ₗ958 9 refl

--   叶 959: 路径 (11, 9, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ959 : Fin 1 → Fin 3 → Trit
A₃₉ₗ959 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ959 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ959 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ959 fzero fzero = refl
orth₃₉ₗ959 fzero (fsuc fzero) = refl
orth₃₉ₗ959 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ959 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ959 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ959 = line-bound≡ B₃₉ A₃₉ₗ959 9 refl

--   叶 960: 路径 (11, 9, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ960 : Fin 3 → Fin 1
s₃₉ₗ960 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 961: 路径 (11, 9, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ961 : Fin 3 → Fin 1
s₃₉ₗ961 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 962: 路径 (11, 9, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ962 : Fin 1 → Fin 3 → Trit
A₃₉ₗ962 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ962 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ962 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ962 fzero fzero = refl
orth₃₉ₗ962 fzero (fsuc fzero) = refl
orth₃₉ₗ962 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ962 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ962 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ962 = line-bound≡ B₃₉ A₃₉ₗ962 9 refl

--   叶 963: 路径 (11, 9, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ963 : Fin 3 → Fin 1
s₃₉ₗ963 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 964: 路径 (11, 9, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ964 : Fin 3 → Fin 1
s₃₉ₗ964 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 965: 路径 (11, 9, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ965 : Fin 1 → Fin 3 → Trit
A₃₉ₗ965 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ965 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ965 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ965 fzero fzero = refl
orth₃₉ₗ965 fzero (fsuc fzero) = refl
orth₃₉ₗ965 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ965 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ965 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ965 = line-bound≡ B₃₉ A₃₉ₗ965 9 refl

--   叶 966: 路径 (11, 9, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ966 : Fin 1 → Fin 3 → Trit
A₃₉ₗ966 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ966 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ966 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ966 fzero fzero = refl
orth₃₉ₗ966 fzero (fsuc fzero) = refl
orth₃₉ₗ966 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ966 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ966 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ966 = line-bound≡ B₃₉ A₃₉ₗ966 9 refl

--   叶 967: 路径 (11, 9, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ967 : Fin 3 → Fin 1
s₃₉ₗ967 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 968: 路径 (11, 9, 3, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ968 : Fin 3 → Fin 1
s₃₉ₗ968 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 969: 路径 (11, 9, 3, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ969 : Fin 1 → Fin 3 → Trit
A₃₉ₗ969 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ969 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ969 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ969 fzero fzero = refl
orth₃₉ₗ969 fzero (fsuc fzero) = refl
orth₃₉ₗ969 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ969 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ969 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ969 = line-bound≡ B₃₉ A₃₉ₗ969 9 refl

--   叶 970: 路径 (11, 9, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ970 : Fin 3 → Fin 1
s₃₉ₗ970 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 971: 路径 (11, 9, 3, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ971 : Fin 3 → Fin 1
s₃₉ₗ971 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 972: 路径 (11, 9, 3, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ972 : Fin 1 → Fin 3 → Trit
A₃₉ₗ972 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ972 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ972 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ972 fzero fzero = refl
orth₃₉ₗ972 fzero (fsuc fzero) = refl
orth₃₉ₗ972 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ972 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ972 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ972 = line-bound≡ B₃₉ A₃₉ₗ972 9 refl

--   叶 973: 路径 (11, 9, 3, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ973 : Fin 1 → Fin 3 → Trit
A₃₉ₗ973 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ973 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ973 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ973 fzero fzero = refl
orth₃₉ₗ973 fzero (fsuc fzero) = refl
orth₃₉ₗ973 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ973 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ973 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ973 = line-bound≡ B₃₉ A₃₉ₗ973 9 refl

--   叶 974: 路径 (11, 9, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ974 : Fin 3 → Fin 1
s₃₉ₗ974 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 975: 路径 (11, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ975 : Fin 3 → Fin 1
s₃₉ₗ975 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 976: 路径 (11, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ976 : Fin 3 → Fin 1
s₃₉ₗ976 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 977: 路径 (11, 9, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ977 : Fin 1 → Fin 3 → Trit
A₃₉ₗ977 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ977 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ977 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ977 fzero fzero = refl
orth₃₉ₗ977 fzero (fsuc fzero) = refl
orth₃₉ₗ977 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ977 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ977 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ977 = line-bound≡ B₃₉ A₃₉ₗ977 9 refl

--   叶 978: 路径 (11, 9, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ978 : Fin 3 → Fin 1
s₃₉ₗ978 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 979: 路径 (11, 9, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ979 : Fin 3 → Fin 1
s₃₉ₗ979 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 980: 路径 (11, 9, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ980 : Fin 1 → Fin 3 → Trit
A₃₉ₗ980 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ980 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ980 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ980 fzero fzero = refl
orth₃₉ₗ980 fzero (fsuc fzero) = refl
orth₃₉ₗ980 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ980 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ980 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ980 = line-bound≡ B₃₉ A₃₉ₗ980 9 refl

--   叶 981: 路径 (11, 9, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ981 : Fin 1 → Fin 3 → Trit
A₃₉ₗ981 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ981 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ981 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ981 fzero fzero = refl
orth₃₉ₗ981 fzero (fsuc fzero) = refl
orth₃₉ₗ981 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ981 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ981 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ981 = line-bound≡ B₃₉ A₃₉ₗ981 9 refl

--   叶 982: 路径 (11, 9, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ982 : Fin 3 → Fin 1
s₃₉ₗ982 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 983: 路径 (11, 9, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ983 : Fin 3 → Fin 1
s₃₉ₗ983 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 984: 路径 (11, 9, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ984 : Fin 1 → Fin 3 → Trit
A₃₉ₗ984 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ984 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ984 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ984 fzero fzero = refl
orth₃₉ₗ984 fzero (fsuc fzero) = refl
orth₃₉ₗ984 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ984 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ984 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ984 = line-bound≡ B₃₉ A₃₉ₗ984 9 refl

--   叶 985: 路径 (11, 9, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ985 : Fin 3 → Fin 1
s₃₉ₗ985 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 986: 路径 (11, 9, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ986 : Fin 3 → Fin 1
s₃₉ₗ986 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 987: 路径 (11, 9, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ987 : Fin 1 → Fin 3 → Trit
A₃₉ₗ987 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ987 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ987 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ987 fzero fzero = refl
orth₃₉ₗ987 fzero (fsuc fzero) = refl
orth₃₉ₗ987 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ987 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ987 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ987 = line-bound≡ B₃₉ A₃₉ₗ987 9 refl

--   叶 988: 路径 (11, 9, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ988 : Fin 1 → Fin 3 → Trit
A₃₉ₗ988 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ988 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ988 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ988 fzero fzero = refl
orth₃₉ₗ988 fzero (fsuc fzero) = refl
orth₃₉ₗ988 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ988 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ988 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ988 = line-bound≡ B₃₉ A₃₉ₗ988 9 refl

--   叶 989: 路径 (11, 9, 4, 3, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ989 : Fin 3 → Fin 1
s₃₉ₗ989 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 990: 路径 (11, 9, 4, 3, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ990 : Fin 3 → Fin 1
s₃₉ₗ990 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 991: 路径 (11, 9, 4, 3, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ991 : Fin 1 → Fin 3 → Trit
A₃₉ₗ991 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ991 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ991 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ991 fzero fzero = refl
orth₃₉ₗ991 fzero (fsuc fzero) = refl
orth₃₉ₗ991 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ991 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ991 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ991 = line-bound≡ B₃₉ A₃₉ₗ991 9 refl

--   叶 992: 路径 (11, 9, 4, 3, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ992 : Fin 3 → Fin 1
s₃₉ₗ992 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 993: 路径 (11, 9, 4, 3, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ993 : Fin 3 → Fin 1
s₃₉ₗ993 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 994: 路径 (11, 9, 4, 3, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ994 : Fin 1 → Fin 3 → Trit
A₃₉ₗ994 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ994 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ994 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ994 fzero fzero = refl
orth₃₉ₗ994 fzero (fsuc fzero) = refl
orth₃₉ₗ994 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ994 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ994 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ994 = line-bound≡ B₃₉ A₃₉ₗ994 9 refl

--   叶 995: 路径 (11, 9, 4, 3, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ995 : Fin 1 → Fin 3 → Trit
A₃₉ₗ995 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ995 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ995 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ995 fzero fzero = refl
orth₃₉ₗ995 fzero (fsuc fzero) = refl
orth₃₉ₗ995 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ995 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ995 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ995 = line-bound≡ B₃₉ A₃₉ₗ995 9 refl

--   叶 996: 路径 (11, 9, 4, 3, 3, 3), 选格 [3, 4, 5], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ996 : Fin 3 → Fin 1
s₃₉ₗ996 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 997: 路径 (11, 9, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ997 : Fin 3 → Fin 1
s₃₉ₗ997 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 998: 路径 (11, 9, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ998 : Fin 3 → Fin 1
s₃₉ₗ998 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 999: 路径 (11, 9, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ999 : Fin 1 → Fin 3 → Trit
A₃₉ₗ999 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ999 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ999 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ999 fzero fzero = refl
orth₃₉ₗ999 fzero (fsuc fzero) = refl
orth₃₉ₗ999 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ999 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ999 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ999 = line-bound≡ B₃₉ A₃₉ₗ999 9 refl

--   叶 1000: 路径 (11, 9, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1000 : Fin 3 → Fin 1
s₃₉ₗ1000 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1001: 路径 (11, 9, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1001 : Fin 3 → Fin 1
s₃₉ₗ1001 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1002: 路径 (11, 9, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1002 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1002 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1002 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1002 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1002 fzero fzero = refl
orth₃₉ₗ1002 fzero (fsuc fzero) = refl
orth₃₉ₗ1002 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1002 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1002 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1002 = line-bound≡ B₃₉ A₃₉ₗ1002 9 refl

--   叶 1003: 路径 (11, 9, 4, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1003 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1003 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1003 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1003 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1003 fzero fzero = refl
orth₃₉ₗ1003 fzero (fsuc fzero) = refl
orth₃₉ₗ1003 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1003 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1003 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1003 = line-bound≡ B₃₉ A₃₉ₗ1003 9 refl

--   叶 1004: 路径 (11, 9, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1004 : Fin 3 → Fin 1
s₃₉ₗ1004 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1005: 路径 (11, 9, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1005 : Fin 3 → Fin 1
s₃₉ₗ1005 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1006: 路径 (11, 9, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1006 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1006 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1006 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1006 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1006 fzero fzero = refl
orth₃₉ₗ1006 fzero (fsuc fzero) = refl
orth₃₉ₗ1006 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1006 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1006 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1006 = line-bound≡ B₃₉ A₃₉ₗ1006 9 refl

--   叶 1007: 路径 (11, 9, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1007 : Fin 3 → Fin 1
s₃₉ₗ1007 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1008: 路径 (11, 9, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1008 : Fin 3 → Fin 1
s₃₉ₗ1008 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1009: 路径 (11, 9, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1009 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1009 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1009 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1009 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1009 fzero fzero = refl
orth₃₉ₗ1009 fzero (fsuc fzero) = refl
orth₃₉ₗ1009 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1009 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1009 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1009 = line-bound≡ B₃₉ A₃₉ₗ1009 9 refl

--   叶 1010: 路径 (11, 9, 4, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1010 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1010 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1010 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1010 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1010 fzero fzero = refl
orth₃₉ₗ1010 fzero (fsuc fzero) = refl
orth₃₉ₗ1010 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1010 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1010 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1010 = line-bound≡ B₃₉ A₃₉ₗ1010 9 refl

--   叶 1011: 路径 (11, 9, 4, 4, 3, 3), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₃₉ₗ1011 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1011 fzero = vec₃ T₁ T₀ T₁
M₃₉ₗ1011 : Fin 6 → Fin 6
M₃₉ₗ1011 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₃₉ₗ1011 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₉ₗ1011 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₃₉ₗ1011 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₃₉ₗ1011 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₃₉ₗ1011 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₃₉ₗ1011 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₃₉ₗ1011 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (M₃₉ₗ1011 q)) k)) ≡ T₀
orth₃₉ₗ1011 fzero fzero = refl
orth₃₉ₗ1011 fzero (fsuc fzero) = refl
orth₃₉ₗ1011 fzero (fsuc (fsuc fzero)) = refl
orth₃₉ₗ1011 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₃₉ₗ1011 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₃₉ₗ1011 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₃₉ₗ1011-inj : ∀ q q′ → M₃₉ₗ1011 q ≡ M₃₉ₗ1011 q′ → q ≡ q′
M₃₉ₗ1011-inj fzero fzero refl = refl
M₃₉ₗ1011-inj fzero (fsuc fzero) ()
M₃₉ₗ1011-inj fzero (fsuc (fsuc fzero)) ()
M₃₉ₗ1011-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1011-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1011-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1011-inj (fsuc fzero) fzero ()
M₃₉ₗ1011-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₉ₗ1011-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₉ₗ1011-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1011-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1011-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1011-inj (fsuc (fsuc fzero)) fzero ()
M₃₉ₗ1011-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₉ₗ1011-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₉ₗ1011-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1011-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1011-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1011-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₃₉ₗ1011 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1011 c k) ⊗ (T₃₉ k y z))) r → 6 ≤ r
hyp₃₉ₗ1011 = line-bound≡ B₃₉ A₃₉ₗ1011 6 refl

--   叶 1012: 路径 (11, 9, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1012 : Fin 3 → Fin 1
s₃₉ₗ1012 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1013: 路径 (11, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1013 : Fin 1 → Fin 1
s₃₉ₗ1013 = (λ { fzero → fzero })

--   叶 1014: 路径 (11, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1014 : Fin 1 → Fin 1
s₃₉ₗ1014 = (λ { fzero → fzero })

--   叶 1015: 路径 (11, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1015 : Fin 3 → Fin 1
s₃₉ₗ1015 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1016: 路径 (11, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1016 : Fin 3 → Fin 1
s₃₉ₗ1016 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1017: 路径 (11, 9, 7, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1017 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1017 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1017 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1017 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1017 fzero fzero = refl
orth₃₉ₗ1017 fzero (fsuc fzero) = refl
orth₃₉ₗ1017 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1017 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1017 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1017 = line-bound≡ B₃₉ A₃₉ₗ1017 9 refl

--   叶 1018: 路径 (11, 9, 7, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1018 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1018 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1018 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1018 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1018 fzero fzero = refl
orth₃₉ₗ1018 fzero (fsuc fzero) = refl
orth₃₉ₗ1018 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1018 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1018 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1018 = line-bound≡ B₃₉ A₃₉ₗ1018 9 refl

--   叶 1019: 路径 (11, 9, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1019 : Fin 3 → Fin 1
s₃₉ₗ1019 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1020: 路径 (11, 9, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1020 : Fin 3 → Fin 1
s₃₉ₗ1020 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1021: 路径 (11, 9, 7, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1021 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1021 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1021 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1021 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1021 fzero fzero = refl
orth₃₉ₗ1021 fzero (fsuc fzero) = refl
orth₃₉ₗ1021 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1021 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1021 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1021 = line-bound≡ B₃₉ A₃₉ₗ1021 9 refl

--   叶 1022: 路径 (11, 9, 7, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1022 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1022 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1022 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1022 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1022 fzero fzero = refl
orth₃₉ₗ1022 fzero (fsuc fzero) = refl
orth₃₉ₗ1022 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1022 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1022 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1022 = line-bound≡ B₃₉ A₃₉ₗ1022 9 refl

--   叶 1023: 路径 (11, 9, 7, 3, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1023 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1023 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1023 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1023 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1023 fzero fzero = refl
orth₃₉ₗ1023 fzero (fsuc fzero) = refl
orth₃₉ₗ1023 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1023 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1023 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1023 = line-bound≡ B₃₉ A₃₉ₗ1023 9 refl

--   叶 1024: 路径 (11, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1024 : Fin 3 → Fin 1
s₃₉ₗ1024 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1025: 路径 (11, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1025 : Fin 3 → Fin 1
s₃₉ₗ1025 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1026: 路径 (11, 9, 7, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1026 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1026 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1026 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1026 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1026 fzero fzero = refl
orth₃₉ₗ1026 fzero (fsuc fzero) = refl
orth₃₉ₗ1026 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1026 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1026 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1026 = line-bound≡ B₃₉ A₃₉ₗ1026 9 refl

--   叶 1027: 路径 (11, 9, 7, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1027 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1027 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1027 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1027 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1027 fzero fzero = refl
orth₃₉ₗ1027 fzero (fsuc fzero) = refl
orth₃₉ₗ1027 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1027 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1027 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1027 = line-bound≡ B₃₉ A₃₉ₗ1027 9 refl

--   叶 1028: 路径 (11, 9, 7, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1028 : Fin 3 → Fin 1
s₃₉ₗ1028 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1029: 路径 (11, 9, 7, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1029 : Fin 3 → Fin 1
s₃₉ₗ1029 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1030: 路径 (11, 9, 7, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1030 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1030 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1030 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1030 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1030 fzero fzero = refl
orth₃₉ₗ1030 fzero (fsuc fzero) = refl
orth₃₉ₗ1030 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1030 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1030 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1030 = line-bound≡ B₃₉ A₃₉ₗ1030 9 refl

--   叶 1031: 路径 (11, 9, 7, 4, 3, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1031 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1031 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1031 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1031 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1031 fzero fzero = refl
orth₃₉ₗ1031 fzero (fsuc fzero) = refl
orth₃₉ₗ1031 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1031 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1031 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1031 = line-bound≡ B₃₉ A₃₉ₗ1031 9 refl

--   叶 1032: 路径 (11, 9, 7, 4, 3, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1032 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1032 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1032 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1032 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1032 fzero fzero = refl
orth₃₉ₗ1032 fzero (fsuc fzero) = refl
orth₃₉ₗ1032 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1032 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1032 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1032 = line-bound≡ B₃₉ A₃₉ₗ1032 9 refl

--   叶 1033: 路径 (11, 9, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1033 : Fin 3 → Fin 1
s₃₉ₗ1033 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1034: 路径 (11, 9, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1034 : Fin 3 → Fin 1
s₃₉ₗ1034 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1035: 路径 (11, 9, 7, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1035 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1035 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1035 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1035 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1035 fzero fzero = refl
orth₃₉ₗ1035 fzero (fsuc fzero) = refl
orth₃₉ₗ1035 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1035 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1035 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1035 = line-bound≡ B₃₉ A₃₉ₗ1035 9 refl

--   叶 1036: 路径 (11, 9, 7, 4, 4, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1036 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1036 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1036 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1036 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1036 fzero fzero = refl
orth₃₉ₗ1036 fzero (fsuc fzero) = refl
orth₃₉ₗ1036 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1036 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1036 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1036 = line-bound≡ B₃₉ A₃₉ₗ1036 9 refl

--   叶 1037: 路径 (11, 9, 7, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1037 : Fin 3 → Fin 1
s₃₉ₗ1037 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1038: 路径 (11, 9, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1038 : Fin 3 → Fin 1
s₃₉ₗ1038 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1039: 路径 (11, 9, 7, 4, 4, 3, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1039 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1039 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1039 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1039 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1039 fzero fzero = refl
orth₃₉ₗ1039 fzero (fsuc fzero) = refl
orth₃₉ₗ1039 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1039 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1039 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1039 = line-bound≡ B₃₉ A₃₉ₗ1039 9 refl

--   叶 1040: 路径 (11, 9, 7, 4, 4, 3, 2), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1040 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1040 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1040 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1040 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1040 fzero fzero = refl
orth₃₉ₗ1040 fzero (fsuc fzero) = refl
orth₃₉ₗ1040 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1040 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1040 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1040 = line-bound≡ B₃₉ A₃₉ₗ1040 9 refl

--   叶 1041: 路径 (11, 9, 7, 4, 4, 3, 3), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1041 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1041 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1041 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1041 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1041 fzero fzero = refl
orth₃₉ₗ1041 fzero (fsuc fzero) = refl
orth₃₉ₗ1041 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1041 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1041 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1041 = line-bound≡ B₃₉ A₃₉ₗ1041 9 refl

--   叶 1042: 路径 (11, 9, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1042 : Fin 3 → Fin 1
s₃₉ₗ1042 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1043: 路径 (11, 9, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1043 : Fin 1 → Fin 1
s₃₉ₗ1043 = (λ { fzero → fzero })

--   叶 1044: 路径 (11, 9, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1044 : Fin 1 → Fin 1
s₃₉ₗ1044 = (λ { fzero → fzero })

--   叶 1045: 路径 (11, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1045 : Fin 2 → Fin 1
s₃₉ₗ1045 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1046: 路径 (11, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1046 : Fin 3 → Fin 1
s₃₉ₗ1046 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1047: 路径 (11, 9, 8, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1047 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1047 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1047 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1047 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1047 fzero fzero = refl
orth₃₉ₗ1047 fzero (fsuc fzero) = refl
orth₃₉ₗ1047 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1047 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1047 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1047 = line-bound≡ B₃₉ A₃₉ₗ1047 9 refl

--   叶 1048: 路径 (11, 9, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1048 : Fin 3 → Fin 1
s₃₉ₗ1048 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1049: 路径 (11, 9, 8, 2, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1049 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1049 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1049 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1049 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1049 fzero fzero = refl
orth₃₉ₗ1049 fzero (fsuc fzero) = refl
orth₃₉ₗ1049 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1049 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1049 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1049 = line-bound≡ B₃₉ A₃₉ₗ1049 9 refl

--   叶 1050: 路径 (11, 9, 8, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1050 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1050 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1050 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1050 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1050 fzero fzero = refl
orth₃₉ₗ1050 fzero (fsuc fzero) = refl
orth₃₉ₗ1050 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1050 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1050 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1050 = line-bound≡ B₃₉ A₃₉ₗ1050 9 refl

--   叶 1051: 路径 (11, 9, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1051 : Fin 3 → Fin 1
s₃₉ₗ1051 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1052: 路径 (11, 9, 8, 3, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1052 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1052 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1052 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1052 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1052 fzero fzero = refl
orth₃₉ₗ1052 fzero (fsuc fzero) = refl
orth₃₉ₗ1052 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1052 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1052 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1052 = line-bound≡ B₃₉ A₃₉ₗ1052 9 refl

--   叶 1053: 路径 (11, 9, 8, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1053 : Fin 3 → Fin 1
s₃₉ₗ1053 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1054: 路径 (11, 9, 8, 3, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1054 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1054 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1054 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1054 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1054 fzero fzero = refl
orth₃₉ₗ1054 fzero (fsuc fzero) = refl
orth₃₉ₗ1054 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1054 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1054 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1054 = line-bound≡ B₃₉ A₃₉ₗ1054 9 refl

--   叶 1055: 路径 (11, 9, 8, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1055 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1055 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1055 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1055 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1055 fzero fzero = refl
orth₃₉ₗ1055 fzero (fsuc fzero) = refl
orth₃₉ₗ1055 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1055 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1055 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1055 = line-bound≡ B₃₉ A₃₉ₗ1055 9 refl

--   叶 1056: 路径 (11, 9, 8, 3, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1056 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1056 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1056 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1056 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1056 fzero fzero = refl
orth₃₉ₗ1056 fzero (fsuc fzero) = refl
orth₃₉ₗ1056 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1056 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1056 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1056 = line-bound≡ B₃₉ A₃₉ₗ1056 9 refl

--   叶 1057: 路径 (11, 9, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1057 : Fin 3 → Fin 1
s₃₉ₗ1057 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1058: 路径 (11, 9, 8, 4, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1058 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1058 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1058 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1058 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1058 fzero fzero = refl
orth₃₉ₗ1058 fzero (fsuc fzero) = refl
orth₃₉ₗ1058 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1058 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1058 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1058 = line-bound≡ B₃₉ A₃₉ₗ1058 9 refl

--   叶 1059: 路径 (11, 9, 8, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1059 : Fin 3 → Fin 1
s₃₉ₗ1059 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1060: 路径 (11, 9, 8, 4, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1060 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1060 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1060 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1060 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1060 fzero fzero = refl
orth₃₉ₗ1060 fzero (fsuc fzero) = refl
orth₃₉ₗ1060 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1060 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1060 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1060 = line-bound≡ B₃₉ A₃₉ₗ1060 9 refl

--   叶 1061: 路径 (11, 9, 8, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1061 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1061 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1061 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1061 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1061 fzero fzero = refl
orth₃₉ₗ1061 fzero (fsuc fzero) = refl
orth₃₉ₗ1061 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1061 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1061 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1061 = line-bound≡ B₃₉ A₃₉ₗ1061 9 refl

--   叶 1062: 路径 (11, 9, 8, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1062 : Fin 3 → Fin 1
s₃₉ₗ1062 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1063: 路径 (11, 9, 8, 4, 3, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1063 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1063 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1063 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1063 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1063 fzero fzero = refl
orth₃₉ₗ1063 fzero (fsuc fzero) = refl
orth₃₉ₗ1063 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1063 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1063 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1063 = line-bound≡ B₃₉ A₃₉ₗ1063 9 refl

--   叶 1064: 路径 (11, 9, 8, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1064 : Fin 3 → Fin 1
s₃₉ₗ1064 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1065: 路径 (11, 9, 8, 4, 3, 2, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1065 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1065 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1065 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1065 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1065 fzero fzero = refl
orth₃₉ₗ1065 fzero (fsuc fzero) = refl
orth₃₉ₗ1065 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1065 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1065 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1065 = line-bound≡ B₃₉ A₃₉ₗ1065 9 refl

--   叶 1066: 路径 (11, 9, 8, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1066 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1066 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1066 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1066 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1066 fzero fzero = refl
orth₃₉ₗ1066 fzero (fsuc fzero) = refl
orth₃₉ₗ1066 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1066 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1066 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1066 = line-bound≡ B₃₉ A₃₉ₗ1066 9 refl

--   叶 1067: 路径 (11, 9, 8, 4, 3, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1067 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1067 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1067 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1067 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1067 fzero fzero = refl
orth₃₉ₗ1067 fzero (fsuc fzero) = refl
orth₃₉ₗ1067 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1067 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1067 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1067 = line-bound≡ B₃₉ A₃₉ₗ1067 9 refl

--   叶 1068: 路径 (11, 9, 8, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1068 : Fin 3 → Fin 1
s₃₉ₗ1068 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1069: 路径 (11, 9, 8, 4, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1069 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1069 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1069 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1069 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1069 fzero fzero = refl
orth₃₉ₗ1069 fzero (fsuc fzero) = refl
orth₃₉ₗ1069 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1069 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1069 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1069 = line-bound≡ B₃₉ A₃₉ₗ1069 9 refl

--   叶 1070: 路径 (11, 9, 8, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1070 : Fin 3 → Fin 1
s₃₉ₗ1070 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1071: 路径 (11, 9, 8, 4, 4, 2, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1071 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1071 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1071 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1071 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1071 fzero fzero = refl
orth₃₉ₗ1071 fzero (fsuc fzero) = refl
orth₃₉ₗ1071 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1071 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1071 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1071 = line-bound≡ B₃₉ A₃₉ₗ1071 9 refl

--   叶 1072: 路径 (11, 9, 8, 4, 4, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1072 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1072 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1072 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1072 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1072 fzero fzero = refl
orth₃₉ₗ1072 fzero (fsuc fzero) = refl
orth₃₉ₗ1072 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1072 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1072 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1072 = line-bound≡ B₃₉ A₃₉ₗ1072 9 refl

--   叶 1073: 路径 (11, 9, 8, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1073 : Fin 3 → Fin 1
s₃₉ₗ1073 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1074: 路径 (11, 9, 8, 4, 4, 3, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1074 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1074 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1074 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1074 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1074 fzero fzero = refl
orth₃₉ₗ1074 fzero (fsuc fzero) = refl
orth₃₉ₗ1074 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1074 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1074 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1074 = line-bound≡ B₃₉ A₃₉ₗ1074 9 refl

--   叶 1075: 路径 (11, 9, 8, 4, 4, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1075 : Fin 3 → Fin 1
s₃₉ₗ1075 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1076: 路径 (11, 9, 8, 4, 4, 3, 2, 1), 选格 [0, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1076 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1076 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1076 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1076 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1076 fzero fzero = refl
orth₃₉ₗ1076 fzero (fsuc fzero) = refl
orth₃₉ₗ1076 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1076 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1076 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1076 = line-bound≡ B₃₉ A₃₉ₗ1076 9 refl

--   叶 1077: 路径 (11, 9, 8, 4, 4, 3, 2, 2), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1077 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1077 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1077 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1077 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1077 fzero fzero = refl
orth₃₉ₗ1077 fzero (fsuc fzero) = refl
orth₃₉ₗ1077 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1077 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1077 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1077 = line-bound≡ B₃₉ A₃₉ₗ1077 9 refl

--   叶 1078: 路径 (11, 9, 8, 4, 4, 3, 3), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1078 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1078 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1078 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1078 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1078 fzero fzero = refl
orth₃₉ₗ1078 fzero (fsuc fzero) = refl
orth₃₉ₗ1078 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1078 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1078 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1078 = line-bound≡ B₃₉ A₃₉ₗ1078 9 refl

--   叶 1079: 路径 (11, 9, 8, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1079 : Fin 3 → Fin 1
s₃₉ₗ1079 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1080: 路径 (11, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1080 : Fin 1 → Fin 1
s₃₉ₗ1080 = (λ { fzero → fzero })

--   叶 1081: 路径 (11, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1081 : Fin 1 → Fin 1
s₃₉ₗ1081 = (λ { fzero → fzero })

--   叶 1082: 路径 (11, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1082 : Fin 3 → Fin 1
s₃₉ₗ1082 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1083: 路径 (11, 9, 8, 7, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1083 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1083 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1083 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1083 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1083 fzero fzero = refl
orth₃₉ₗ1083 fzero (fsuc fzero) = refl
orth₃₉ₗ1083 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1083 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1083 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1083 = line-bound≡ B₃₉ A₃₉ₗ1083 9 refl

--   叶 1084: 路径 (11, 9, 8, 7, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1084 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1084 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1084 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1084 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1084 fzero fzero = refl
orth₃₉ₗ1084 fzero (fsuc fzero) = refl
orth₃₉ₗ1084 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1084 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1084 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1084 = line-bound≡ B₃₉ A₃₉ₗ1084 9 refl

--   叶 1085: 路径 (11, 9, 8, 7, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1085 : Fin 3 → Fin 1
s₃₉ₗ1085 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1086: 路径 (11, 9, 8, 7, 3, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1086 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1086 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1086 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1086 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1086 fzero fzero = refl
orth₃₉ₗ1086 fzero (fsuc fzero) = refl
orth₃₉ₗ1086 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1086 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1086 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1086 = line-bound≡ B₃₉ A₃₉ₗ1086 9 refl

--   叶 1087: 路径 (11, 9, 8, 7, 3, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1087 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1087 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1087 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1087 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1087 fzero fzero = refl
orth₃₉ₗ1087 fzero (fsuc fzero) = refl
orth₃₉ₗ1087 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1087 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1087 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1087 = line-bound≡ B₃₉ A₃₉ₗ1087 9 refl

--   叶 1088: 路径 (11, 9, 8, 7, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1088 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1088 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1088 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1088 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1088 fzero fzero = refl
orth₃₉ₗ1088 fzero (fsuc fzero) = refl
orth₃₉ₗ1088 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1088 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1088 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1088 = line-bound≡ B₃₉ A₃₉ₗ1088 9 refl

--   叶 1089: 路径 (11, 9, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1089 : Fin 3 → Fin 1
s₃₉ₗ1089 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1090: 路径 (11, 9, 8, 7, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1090 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1090 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1090 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1090 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1090 fzero fzero = refl
orth₃₉ₗ1090 fzero (fsuc fzero) = refl
orth₃₉ₗ1090 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1090 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1090 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1090 = line-bound≡ B₃₉ A₃₉ₗ1090 9 refl

--   叶 1091: 路径 (11, 9, 8, 7, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1091 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1091 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1091 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1091 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1091 fzero fzero = refl
orth₃₉ₗ1091 fzero (fsuc fzero) = refl
orth₃₉ₗ1091 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1091 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1091 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1091 = line-bound≡ B₃₉ A₃₉ₗ1091 9 refl

--   叶 1092: 路径 (11, 9, 8, 7, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1092 : Fin 3 → Fin 1
s₃₉ₗ1092 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1093: 路径 (11, 9, 8, 7, 4, 3, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1093 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1093 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1093 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1093 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1093 fzero fzero = refl
orth₃₉ₗ1093 fzero (fsuc fzero) = refl
orth₃₉ₗ1093 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1093 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1093 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1093 = line-bound≡ B₃₉ A₃₉ₗ1093 9 refl

--   叶 1094: 路径 (11, 9, 8, 7, 4, 3, 2), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1094 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1094 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1094 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1094 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1094 fzero fzero = refl
orth₃₉ₗ1094 fzero (fsuc fzero) = refl
orth₃₉ₗ1094 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1094 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1094 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1094 = line-bound≡ B₃₉ A₃₉ₗ1094 9 refl

--   叶 1095: 路径 (11, 9, 8, 7, 4, 3, 3), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1095 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1095 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1095 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1095 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1095 fzero fzero = refl
orth₃₉ₗ1095 fzero (fsuc fzero) = refl
orth₃₉ₗ1095 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1095 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1095 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1095 = line-bound≡ B₃₉ A₃₉ₗ1095 9 refl

--   叶 1096: 路径 (11, 9, 8, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1096 : Fin 3 → Fin 1
s₃₉ₗ1096 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1097: 路径 (11, 9, 8, 7, 4, 4, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1097 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1097 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1097 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1097 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1097 fzero fzero = refl
orth₃₉ₗ1097 fzero (fsuc fzero) = refl
orth₃₉ₗ1097 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1097 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1097 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1097 = line-bound≡ B₃₉ A₃₉ₗ1097 9 refl

--   叶 1098: 路径 (11, 9, 8, 7, 4, 4, 2), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1098 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1098 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1098 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1098 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1098 fzero fzero = refl
orth₃₉ₗ1098 fzero (fsuc fzero) = refl
orth₃₉ₗ1098 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1098 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1098 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1098 = line-bound≡ B₃₉ A₃₉ₗ1098 9 refl

--   叶 1099: 路径 (11, 9, 8, 7, 4, 4, 3, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1099 : Fin 3 → Fin 1
s₃₉ₗ1099 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1100: 路径 (11, 9, 8, 7, 4, 4, 3, 1), 选格 [0, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1100 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1100 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1100 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1100 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1100 fzero fzero = refl
orth₃₉ₗ1100 fzero (fsuc fzero) = refl
orth₃₉ₗ1100 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1100 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1100 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1100 = line-bound≡ B₃₉ A₃₉ₗ1100 9 refl

--   叶 1101: 路径 (11, 9, 8, 7, 4, 4, 3, 2), 选格 [0, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1101 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1101 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1101 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1101 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1101 fzero fzero = refl
orth₃₉ₗ1101 fzero (fsuc fzero) = refl
orth₃₉ₗ1101 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1101 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1101 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1101 = line-bound≡ B₃₉ A₃₉ₗ1101 9 refl

--   叶 1102: 路径 (11, 9, 8, 7, 4, 4, 3, 3), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1102 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1102 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1102 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1102 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1102 fzero fzero = refl
orth₃₉ₗ1102 fzero (fsuc fzero) = refl
orth₃₉ₗ1102 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1102 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1102 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1102 = line-bound≡ B₃₉ A₃₉ₗ1102 9 refl

--   叶 1103: 路径 (11, 9, 8, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1103 : Fin 3 → Fin 1
s₃₉ₗ1103 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1104: 路径 (11, 9, 8, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1104 : Fin 1 → Fin 1
s₃₉ₗ1104 = (λ { fzero → fzero })

--   叶 1105: 路径 (11, 9, 8, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1105 : Fin 1 → Fin 1
s₃₉ₗ1105 = (λ { fzero → fzero })

--   叶 1106: 路径 (11, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1106 : Fin 2 → Fin 1
s₃₉ₗ1106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1107: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1107 : Fin 2 → Fin 1
s₃₉ₗ1107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1108: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1108 : Fin 2 → Fin 1
s₃₉ₗ1108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1109: 路径 (11, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1109 : Fin 3 → Fin 1
s₃₉ₗ1109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1110: 路径 (11, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1110 : Fin 3 → Fin 1
s₃₉ₗ1110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1111: 路径 (11, 10, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1111 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1111 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1111 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1111 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1111 fzero fzero = refl
orth₃₉ₗ1111 fzero (fsuc fzero) = refl
orth₃₉ₗ1111 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1111 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1111 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1111 = line-bound≡ B₃₉ A₃₉ₗ1111 9 refl

--   叶 1112: 路径 (11, 10, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1112 : Fin 3 → Fin 1
s₃₉ₗ1112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1113: 路径 (11, 10, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1113 : Fin 3 → Fin 1
s₃₉ₗ1113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1114: 路径 (11, 10, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1114 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1114 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1114 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1114 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1114 fzero fzero = refl
orth₃₉ₗ1114 fzero (fsuc fzero) = refl
orth₃₉ₗ1114 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1114 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1114 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1114 = line-bound≡ B₃₉ A₃₉ₗ1114 9 refl

--   叶 1115: 路径 (11, 10, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1115 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1115 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1115 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1115 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1115 fzero fzero = refl
orth₃₉ₗ1115 fzero (fsuc fzero) = refl
orth₃₉ₗ1115 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1115 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1115 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1115 = line-bound≡ B₃₉ A₃₉ₗ1115 9 refl

--   叶 1116: 路径 (11, 10, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1116 : Fin 3 → Fin 1
s₃₉ₗ1116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1117: 路径 (11, 10, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1117 : Fin 3 → Fin 1
s₃₉ₗ1117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1118: 路径 (11, 10, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1118 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1118 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1118 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1118 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1118 fzero fzero = refl
orth₃₉ₗ1118 fzero (fsuc fzero) = refl
orth₃₉ₗ1118 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1118 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1118 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1118 = line-bound≡ B₃₉ A₃₉ₗ1118 9 refl

--   叶 1119: 路径 (11, 10, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1119 : Fin 3 → Fin 1
s₃₉ₗ1119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1120: 路径 (11, 10, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1120 : Fin 3 → Fin 1
s₃₉ₗ1120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1121: 路径 (11, 10, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1121 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1121 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1121 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1121 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1121 fzero fzero = refl
orth₃₉ₗ1121 fzero (fsuc fzero) = refl
orth₃₉ₗ1121 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1121 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1121 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1121 = line-bound≡ B₃₉ A₃₉ₗ1121 9 refl

--   叶 1122: 路径 (11, 10, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1122 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1122 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1122 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1122 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1122 fzero fzero = refl
orth₃₉ₗ1122 fzero (fsuc fzero) = refl
orth₃₉ₗ1122 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1122 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1122 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1122 = line-bound≡ B₃₉ A₃₉ₗ1122 9 refl

--   叶 1123: 路径 (11, 10, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1123 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1123 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1123 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1123 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1123 fzero fzero = refl
orth₃₉ₗ1123 fzero (fsuc fzero) = refl
orth₃₉ₗ1123 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1123 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1123 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1123 = line-bound≡ B₃₉ A₃₉ₗ1123 9 refl

--   叶 1124: 路径 (11, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1124 : Fin 3 → Fin 1
s₃₉ₗ1124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1125: 路径 (11, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1125 : Fin 3 → Fin 1
s₃₉ₗ1125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1126: 路径 (11, 10, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1126 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1126 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1126 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1126 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1126 fzero fzero = refl
orth₃₉ₗ1126 fzero (fsuc fzero) = refl
orth₃₉ₗ1126 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1126 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1126 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1126 = line-bound≡ B₃₉ A₃₉ₗ1126 9 refl

--   叶 1127: 路径 (11, 10, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1127 : Fin 3 → Fin 1
s₃₉ₗ1127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1128: 路径 (11, 10, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1128 : Fin 3 → Fin 1
s₃₉ₗ1128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1129: 路径 (11, 10, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1129 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1129 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1129 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1129 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1129 fzero fzero = refl
orth₃₉ₗ1129 fzero (fsuc fzero) = refl
orth₃₉ₗ1129 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1129 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1129 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1129 = line-bound≡ B₃₉ A₃₉ₗ1129 9 refl

--   叶 1130: 路径 (11, 10, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1130 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1130 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1130 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1130 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1130 fzero fzero = refl
orth₃₉ₗ1130 fzero (fsuc fzero) = refl
orth₃₉ₗ1130 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1130 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1130 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1130 = line-bound≡ B₃₉ A₃₉ₗ1130 9 refl

--   叶 1131: 路径 (11, 10, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1131 : Fin 3 → Fin 1
s₃₉ₗ1131 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1132: 路径 (11, 10, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1132 : Fin 3 → Fin 1
s₃₉ₗ1132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1133: 路径 (11, 10, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1133 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1133 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1133 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1133 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1133 fzero fzero = refl
orth₃₉ₗ1133 fzero (fsuc fzero) = refl
orth₃₉ₗ1133 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1133 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1133 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1133 = line-bound≡ B₃₉ A₃₉ₗ1133 9 refl

--   叶 1134: 路径 (11, 10, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1134 : Fin 3 → Fin 1
s₃₉ₗ1134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1135: 路径 (11, 10, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1135 : Fin 3 → Fin 1
s₃₉ₗ1135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1136: 路径 (11, 10, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1136 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1136 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1136 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1136 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1136 fzero fzero = refl
orth₃₉ₗ1136 fzero (fsuc fzero) = refl
orth₃₉ₗ1136 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1136 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1136 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1136 = line-bound≡ B₃₉ A₃₉ₗ1136 9 refl

--   叶 1137: 路径 (11, 10, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1137 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1137 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1137 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1137 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1137 fzero fzero = refl
orth₃₉ₗ1137 fzero (fsuc fzero) = refl
orth₃₉ₗ1137 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1137 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1137 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1137 = line-bound≡ B₃₉ A₃₉ₗ1137 9 refl

--   叶 1138: 路径 (11, 10, 4, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1138 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1138 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1138 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1138 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1138 fzero fzero = refl
orth₃₉ₗ1138 fzero (fsuc fzero) = refl
orth₃₉ₗ1138 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1138 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1138 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1138 = line-bound≡ B₃₉ A₃₉ₗ1138 9 refl

--   叶 1139: 路径 (11, 10, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1139 : Fin 3 → Fin 1
s₃₉ₗ1139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1140: 路径 (11, 10, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1140 : Fin 3 → Fin 1
s₃₉ₗ1140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1141: 路径 (11, 10, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1141 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1141 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1141 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1141 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1141 fzero fzero = refl
orth₃₉ₗ1141 fzero (fsuc fzero) = refl
orth₃₉ₗ1141 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1141 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1141 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1141 = line-bound≡ B₃₉ A₃₉ₗ1141 9 refl

--   叶 1142: 路径 (11, 10, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1142 : Fin 3 → Fin 1
s₃₉ₗ1142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1143: 路径 (11, 10, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1143 : Fin 3 → Fin 1
s₃₉ₗ1143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1144: 路径 (11, 10, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1144 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1144 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1144 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1144 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1144 fzero fzero = refl
orth₃₉ₗ1144 fzero (fsuc fzero) = refl
orth₃₉ₗ1144 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1144 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1144 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1144 = line-bound≡ B₃₉ A₃₉ₗ1144 9 refl

--   叶 1145: 路径 (11, 10, 4, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1145 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1145 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1145 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1145 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1145 fzero fzero = refl
orth₃₉ₗ1145 fzero (fsuc fzero) = refl
orth₃₉ₗ1145 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1145 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1145 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1145 = line-bound≡ B₃₉ A₃₉ₗ1145 9 refl

--   叶 1146: 路径 (11, 10, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1146 : Fin 3 → Fin 1
s₃₉ₗ1146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1147: 路径 (11, 10, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1147 : Fin 3 → Fin 1
s₃₉ₗ1147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1148: 路径 (11, 10, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1148 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1148 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1148 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1148 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1148 fzero fzero = refl
orth₃₉ₗ1148 fzero (fsuc fzero) = refl
orth₃₉ₗ1148 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1148 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1148 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1148 = line-bound≡ B₃₉ A₃₉ₗ1148 9 refl

--   叶 1149: 路径 (11, 10, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1149 : Fin 3 → Fin 1
s₃₉ₗ1149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1150: 路径 (11, 10, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1150 : Fin 3 → Fin 1
s₃₉ₗ1150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1151: 路径 (11, 10, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1151 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1151 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1151 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1151 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1151 fzero fzero = refl
orth₃₉ₗ1151 fzero (fsuc fzero) = refl
orth₃₉ₗ1151 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1151 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1151 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1151 = line-bound≡ B₃₉ A₃₉ₗ1151 9 refl

--   叶 1152: 路径 (11, 10, 4, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1152 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1152 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1152 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1152 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1152 fzero fzero = refl
orth₃₉ₗ1152 fzero (fsuc fzero) = refl
orth₃₉ₗ1152 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1152 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1152 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1152 = line-bound≡ B₃₉ A₃₉ₗ1152 9 refl

--   叶 1153: 路径 (11, 10, 4, 4, 3, 3), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1153 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1153 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1153 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1153 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1153 fzero fzero = refl
orth₃₉ₗ1153 fzero (fsuc fzero) = refl
orth₃₉ₗ1153 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1153 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1153 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1153 = line-bound≡ B₃₉ A₃₉ₗ1153 9 refl

--   叶 1154: 路径 (11, 10, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1154 : Fin 3 → Fin 1
s₃₉ₗ1154 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1155: 路径 (11, 10, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1155 : Fin 1 → Fin 1
s₃₉ₗ1155 = (λ { fzero → fzero })

--   叶 1156: 路径 (11, 10, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1156 : Fin 1 → Fin 1
s₃₉ₗ1156 = (λ { fzero → fzero })

--   叶 1157: 路径 (11, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1157 : Fin 3 → Fin 1
s₃₉ₗ1157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1158: 路径 (11, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1158 : Fin 3 → Fin 1
s₃₉ₗ1158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1159: 路径 (11, 10, 7, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1159 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1159 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1159 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1159 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1159 fzero fzero = refl
orth₃₉ₗ1159 fzero (fsuc fzero) = refl
orth₃₉ₗ1159 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1159 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1159 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1159 = line-bound≡ B₃₉ A₃₉ₗ1159 9 refl

--   叶 1160: 路径 (11, 10, 7, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1160 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1160 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1160 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1160 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1160 fzero fzero = refl
orth₃₉ₗ1160 fzero (fsuc fzero) = refl
orth₃₉ₗ1160 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1160 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1160 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1160 = line-bound≡ B₃₉ A₃₉ₗ1160 9 refl

--   叶 1161: 路径 (11, 10, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1161 : Fin 3 → Fin 1
s₃₉ₗ1161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1162: 路径 (11, 10, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1162 : Fin 3 → Fin 1
s₃₉ₗ1162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1163: 路径 (11, 10, 7, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1163 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1163 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1163 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1163 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1163 fzero fzero = refl
orth₃₉ₗ1163 fzero (fsuc fzero) = refl
orth₃₉ₗ1163 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1163 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1163 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1163 = line-bound≡ B₃₉ A₃₉ₗ1163 9 refl

--   叶 1164: 路径 (11, 10, 7, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1164 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1164 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1164 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1164 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1164 fzero fzero = refl
orth₃₉ₗ1164 fzero (fsuc fzero) = refl
orth₃₉ₗ1164 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1164 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1164 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1164 = line-bound≡ B₃₉ A₃₉ₗ1164 9 refl

--   叶 1165: 路径 (11, 10, 7, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1165 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1165 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1165 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1165 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1165 fzero fzero = refl
orth₃₉ₗ1165 fzero (fsuc fzero) = refl
orth₃₉ₗ1165 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1165 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1165 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1165 = line-bound≡ B₃₉ A₃₉ₗ1165 9 refl

--   叶 1166: 路径 (11, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1166 : Fin 3 → Fin 1
s₃₉ₗ1166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1167: 路径 (11, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1167 : Fin 3 → Fin 1
s₃₉ₗ1167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1168: 路径 (11, 10, 7, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1168 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1168 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1168 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1168 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1168 fzero fzero = refl
orth₃₉ₗ1168 fzero (fsuc fzero) = refl
orth₃₉ₗ1168 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1168 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1168 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1168 = line-bound≡ B₃₉ A₃₉ₗ1168 9 refl

--   叶 1169: 路径 (11, 10, 7, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1169 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1169 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1169 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1169 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1169 fzero fzero = refl
orth₃₉ₗ1169 fzero (fsuc fzero) = refl
orth₃₉ₗ1169 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1169 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1169 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1169 = line-bound≡ B₃₉ A₃₉ₗ1169 9 refl

--   叶 1170: 路径 (11, 10, 7, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1170 : Fin 3 → Fin 1
s₃₉ₗ1170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1171: 路径 (11, 10, 7, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1171 : Fin 3 → Fin 1
s₃₉ₗ1171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1172: 路径 (11, 10, 7, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1172 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1172 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1172 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1172 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1172 fzero fzero = refl
orth₃₉ₗ1172 fzero (fsuc fzero) = refl
orth₃₉ₗ1172 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1172 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1172 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1172 = line-bound≡ B₃₉ A₃₉ₗ1172 9 refl

--   叶 1173: 路径 (11, 10, 7, 4, 3, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1173 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1173 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1173 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1173 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1173 fzero fzero = refl
orth₃₉ₗ1173 fzero (fsuc fzero) = refl
orth₃₉ₗ1173 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1173 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1173 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1173 = line-bound≡ B₃₉ A₃₉ₗ1173 9 refl

--   叶 1174: 路径 (11, 10, 7, 4, 3, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1174 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1174 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1174 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1174 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1174 fzero fzero = refl
orth₃₉ₗ1174 fzero (fsuc fzero) = refl
orth₃₉ₗ1174 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1174 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1174 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1174 = line-bound≡ B₃₉ A₃₉ₗ1174 9 refl

--   叶 1175: 路径 (11, 10, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1175 : Fin 3 → Fin 1
s₃₉ₗ1175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1176: 路径 (11, 10, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1176 : Fin 3 → Fin 1
s₃₉ₗ1176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1177: 路径 (11, 10, 7, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1177 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1177 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1177 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1177 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1177 fzero fzero = refl
orth₃₉ₗ1177 fzero (fsuc fzero) = refl
orth₃₉ₗ1177 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1177 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1177 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1177 = line-bound≡ B₃₉ A₃₉ₗ1177 9 refl

--   叶 1178: 路径 (11, 10, 7, 4, 4, 2), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1178 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1178 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1178 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1178 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1178 fzero fzero = refl
orth₃₉ₗ1178 fzero (fsuc fzero) = refl
orth₃₉ₗ1178 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1178 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1178 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1178 = line-bound≡ B₃₉ A₃₉ₗ1178 9 refl

--   叶 1179: 路径 (11, 10, 7, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1179 : Fin 3 → Fin 1
s₃₉ₗ1179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1180: 路径 (11, 10, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1180 : Fin 3 → Fin 1
s₃₉ₗ1180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1181: 路径 (11, 10, 7, 4, 4, 3, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1181 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1181 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1181 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1181 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1181 fzero fzero = refl
orth₃₉ₗ1181 fzero (fsuc fzero) = refl
orth₃₉ₗ1181 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1181 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1181 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1181 = line-bound≡ B₃₉ A₃₉ₗ1181 9 refl

--   叶 1182: 路径 (11, 10, 7, 4, 4, 3, 2), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1182 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1182 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1182 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1182 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1182 fzero fzero = refl
orth₃₉ₗ1182 fzero (fsuc fzero) = refl
orth₃₉ₗ1182 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1182 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1182 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1182 = line-bound≡ B₃₉ A₃₉ₗ1182 9 refl

--   叶 1183: 路径 (11, 10, 7, 4, 4, 3, 3), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1183 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1183 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1183 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1183 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1183 fzero fzero = refl
orth₃₉ₗ1183 fzero (fsuc fzero) = refl
orth₃₉ₗ1183 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1183 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1183 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1183 = line-bound≡ B₃₉ A₃₉ₗ1183 9 refl

--   叶 1184: 路径 (11, 10, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1184 : Fin 3 → Fin 1
s₃₉ₗ1184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1185: 路径 (11, 10, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1185 : Fin 1 → Fin 1
s₃₉ₗ1185 = (λ { fzero → fzero })

--   叶 1186: 路径 (11, 10, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1186 : Fin 1 → Fin 1
s₃₉ₗ1186 = (λ { fzero → fzero })

--   叶 1187: 路径 (11, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1187 : Fin 2 → Fin 1
s₃₉ₗ1187 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1188: 路径 (11, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1188 : Fin 3 → Fin 1
s₃₉ₗ1188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1189: 路径 (11, 10, 8, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1189 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1189 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1189 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1189 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1189 fzero fzero = refl
orth₃₉ₗ1189 fzero (fsuc fzero) = refl
orth₃₉ₗ1189 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1189 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1189 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1189 = line-bound≡ B₃₉ A₃₉ₗ1189 9 refl

--   叶 1190: 路径 (11, 10, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1190 : Fin 3 → Fin 1
s₃₉ₗ1190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1191: 路径 (11, 10, 8, 2, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1191 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1191 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1191 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1191 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1191 fzero fzero = refl
orth₃₉ₗ1191 fzero (fsuc fzero) = refl
orth₃₉ₗ1191 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1191 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1191 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1191 = line-bound≡ B₃₉ A₃₉ₗ1191 9 refl

--   叶 1192: 路径 (11, 10, 8, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1192 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1192 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1192 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1192 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1192 fzero fzero = refl
orth₃₉ₗ1192 fzero (fsuc fzero) = refl
orth₃₉ₗ1192 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1192 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1192 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1192 = line-bound≡ B₃₉ A₃₉ₗ1192 9 refl

--   叶 1193: 路径 (11, 10, 8, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1193 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1193 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1193 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1193 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1193 fzero fzero = refl
orth₃₉ₗ1193 fzero (fsuc fzero) = refl
orth₃₉ₗ1193 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1193 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1193 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1193 = line-bound≡ B₃₉ A₃₉ₗ1193 9 refl

--   叶 1194: 路径 (11, 10, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1194 : Fin 3 → Fin 1
s₃₉ₗ1194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1195: 路径 (11, 10, 8, 4, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1195 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1195 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1195 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1195 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1195 fzero fzero = refl
orth₃₉ₗ1195 fzero (fsuc fzero) = refl
orth₃₉ₗ1195 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1195 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1195 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1195 = line-bound≡ B₃₉ A₃₉ₗ1195 9 refl

--   叶 1196: 路径 (11, 10, 8, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1196 : Fin 3 → Fin 1
s₃₉ₗ1196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1197: 路径 (11, 10, 8, 4, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1197 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1197 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1197 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1197 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1197 fzero fzero = refl
orth₃₉ₗ1197 fzero (fsuc fzero) = refl
orth₃₉ₗ1197 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1197 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1197 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1197 = line-bound≡ B₃₉ A₃₉ₗ1197 9 refl

--   叶 1198: 路径 (11, 10, 8, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1198 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1198 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1198 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1198 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1198 fzero fzero = refl
orth₃₉ₗ1198 fzero (fsuc fzero) = refl
orth₃₉ₗ1198 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1198 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1198 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1198 = line-bound≡ B₃₉ A₃₉ₗ1198 9 refl

--   叶 1199: 路径 (11, 10, 8, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1199 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1199 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1199 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1199 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1199 fzero fzero = refl
orth₃₉ₗ1199 fzero (fsuc fzero) = refl
orth₃₉ₗ1199 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1199 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1199 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1199 = line-bound≡ B₃₉ A₃₉ₗ1199 9 refl

--   叶 1200: 路径 (11, 10, 8, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1200 : Fin 3 → Fin 1
s₃₉ₗ1200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1201: 路径 (11, 10, 8, 4, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1201 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1201 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1201 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1201 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1201 fzero fzero = refl
orth₃₉ₗ1201 fzero (fsuc fzero) = refl
orth₃₉ₗ1201 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1201 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1201 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1201 = line-bound≡ B₃₉ A₃₉ₗ1201 9 refl

--   叶 1202: 路径 (11, 10, 8, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1202 : Fin 3 → Fin 1
s₃₉ₗ1202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1203: 路径 (11, 10, 8, 4, 4, 2, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1203 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1203 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1203 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1203 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1203 fzero fzero = refl
orth₃₉ₗ1203 fzero (fsuc fzero) = refl
orth₃₉ₗ1203 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1203 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1203 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1203 = line-bound≡ B₃₉ A₃₉ₗ1203 9 refl

--   叶 1204: 路径 (11, 10, 8, 4, 4, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1204 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1204 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1204 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1204 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1204 fzero fzero = refl
orth₃₉ₗ1204 fzero (fsuc fzero) = refl
orth₃₉ₗ1204 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1204 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1204 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1204 = line-bound≡ B₃₉ A₃₉ₗ1204 9 refl

--   叶 1205: 路径 (11, 10, 8, 4, 4, 3), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1205 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1205 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1205 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1205 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1205 fzero fzero = refl
orth₃₉ₗ1205 fzero (fsuc fzero) = refl
orth₃₉ₗ1205 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1205 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1205 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1205 = line-bound≡ B₃₉ A₃₉ₗ1205 9 refl

--   叶 1206: 路径 (11, 10, 8, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1206 : Fin 3 → Fin 1
s₃₉ₗ1206 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1207: 路径 (11, 10, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1207 : Fin 1 → Fin 1
s₃₉ₗ1207 = (λ { fzero → fzero })

--   叶 1208: 路径 (11, 10, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1208 : Fin 1 → Fin 1
s₃₉ₗ1208 = (λ { fzero → fzero })

--   叶 1209: 路径 (11, 10, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1209 : Fin 3 → Fin 1
s₃₉ₗ1209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1210: 路径 (11, 10, 8, 7, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1210 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1210 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1210 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1210 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1210 fzero fzero = refl
orth₃₉ₗ1210 fzero (fsuc fzero) = refl
orth₃₉ₗ1210 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1210 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1210 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1210 = line-bound≡ B₃₉ A₃₉ₗ1210 9 refl

--   叶 1211: 路径 (11, 10, 8, 7, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1211 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1211 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1211 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1211 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1211 fzero fzero = refl
orth₃₉ₗ1211 fzero (fsuc fzero) = refl
orth₃₉ₗ1211 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1211 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1211 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1211 = line-bound≡ B₃₉ A₃₉ₗ1211 9 refl

--   叶 1212: 路径 (11, 10, 8, 7, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1212 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1212 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1212 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1212 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1212 fzero fzero = refl
orth₃₉ₗ1212 fzero (fsuc fzero) = refl
orth₃₉ₗ1212 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1212 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1212 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1212 = line-bound≡ B₃₉ A₃₉ₗ1212 9 refl

--   叶 1213: 路径 (11, 10, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1213 : Fin 3 → Fin 1
s₃₉ₗ1213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1214: 路径 (11, 10, 8, 7, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1214 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1214 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1214 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1214 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1214 fzero fzero = refl
orth₃₉ₗ1214 fzero (fsuc fzero) = refl
orth₃₉ₗ1214 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1214 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1214 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1214 = line-bound≡ B₃₉ A₃₉ₗ1214 9 refl

--   叶 1215: 路径 (11, 10, 8, 7, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1215 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1215 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1215 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1215 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1215 fzero fzero = refl
orth₃₉ₗ1215 fzero (fsuc fzero) = refl
orth₃₉ₗ1215 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1215 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1215 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1215 = line-bound≡ B₃₉ A₃₉ₗ1215 9 refl

--   叶 1216: 路径 (11, 10, 8, 7, 4, 3), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1216 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1216 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1216 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1216 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1216 fzero fzero = refl
orth₃₉ₗ1216 fzero (fsuc fzero) = refl
orth₃₉ₗ1216 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1216 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1216 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1216 = line-bound≡ B₃₉ A₃₉ₗ1216 9 refl

--   叶 1217: 路径 (11, 10, 8, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1217 : Fin 3 → Fin 1
s₃₉ₗ1217 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1218: 路径 (11, 10, 8, 7, 4, 4, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1218 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1218 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1218 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1218 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1218 fzero fzero = refl
orth₃₉ₗ1218 fzero (fsuc fzero) = refl
orth₃₉ₗ1218 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1218 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1218 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1218 = line-bound≡ B₃₉ A₃₉ₗ1218 9 refl

--   叶 1219: 路径 (11, 10, 8, 7, 4, 4, 2), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1219 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1219 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1219 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1219 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1219 fzero fzero = refl
orth₃₉ₗ1219 fzero (fsuc fzero) = refl
orth₃₉ₗ1219 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1219 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1219 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1219 = line-bound≡ B₃₉ A₃₉ₗ1219 9 refl

--   叶 1220: 路径 (11, 10, 8, 7, 4, 4, 3), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1220 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1220 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1220 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1220 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1220 fzero fzero = refl
orth₃₉ₗ1220 fzero (fsuc fzero) = refl
orth₃₉ₗ1220 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1220 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1220 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1220 = line-bound≡ B₃₉ A₃₉ₗ1220 9 refl

--   叶 1221: 路径 (11, 10, 8, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1221 : Fin 3 → Fin 1
s₃₉ₗ1221 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1222: 路径 (11, 10, 8, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1222 : Fin 1 → Fin 1
s₃₉ₗ1222 = (λ { fzero → fzero })

--   叶 1223: 路径 (11, 10, 8, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1223 : Fin 1 → Fin 1
s₃₉ₗ1223 = (λ { fzero → fzero })

--   叶 1224: 路径 (11, 10, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1224 : Fin 2 → Fin 1
s₃₉ₗ1224 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1225: 路径 (11, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1225 : Fin 2 → Fin 1
s₃₉ₗ1225 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1226: 路径 (11, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1226 : Fin 3 → Fin 1
s₃₉ₗ1226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1227: 路径 (11, 10, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1227 : Fin 3 → Fin 1
s₃₉ₗ1227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1228: 路径 (11, 10, 9, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1228 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1228 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1228 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1228 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1228 fzero fzero = refl
orth₃₉ₗ1228 fzero (fsuc fzero) = refl
orth₃₉ₗ1228 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1228 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1228 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1228 = line-bound≡ B₃₉ A₃₉ₗ1228 9 refl

--   叶 1229: 路径 (11, 10, 9, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1229 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1229 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1229 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1229 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1229 fzero fzero = refl
orth₃₉ₗ1229 fzero (fsuc fzero) = refl
orth₃₉ₗ1229 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1229 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1229 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1229 = line-bound≡ B₃₉ A₃₉ₗ1229 9 refl

--   叶 1230: 路径 (11, 10, 9, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1230 : Fin 3 → Fin 1
s₃₉ₗ1230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1231: 路径 (11, 10, 9, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1231 : Fin 3 → Fin 1
s₃₉ₗ1231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1232: 路径 (11, 10, 9, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1232 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1232 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1232 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1232 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1232 fzero fzero = refl
orth₃₉ₗ1232 fzero (fsuc fzero) = refl
orth₃₉ₗ1232 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1232 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1232 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1232 = line-bound≡ B₃₉ A₃₉ₗ1232 9 refl

--   叶 1233: 路径 (11, 10, 9, 3, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1233 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1233 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1233 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1233 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1233 fzero fzero = refl
orth₃₉ₗ1233 fzero (fsuc fzero) = refl
orth₃₉ₗ1233 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1233 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1233 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1233 = line-bound≡ B₃₉ A₃₉ₗ1233 9 refl

--   叶 1234: 路径 (11, 10, 9, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1234 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1234 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1234 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1234 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1234 fzero fzero = refl
orth₃₉ₗ1234 fzero (fsuc fzero) = refl
orth₃₉ₗ1234 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1234 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1234 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1234 = line-bound≡ B₃₉ A₃₉ₗ1234 9 refl

--   叶 1235: 路径 (11, 10, 9, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1235 : Fin 3 → Fin 1
s₃₉ₗ1235 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1236: 路径 (11, 10, 9, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1236 : Fin 3 → Fin 1
s₃₉ₗ1236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1237: 路径 (11, 10, 9, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1237 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1237 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1237 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1237 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1237 fzero fzero = refl
orth₃₉ₗ1237 fzero (fsuc fzero) = refl
orth₃₉ₗ1237 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1237 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1237 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1237 = line-bound≡ B₃₉ A₃₉ₗ1237 9 refl

--   叶 1238: 路径 (11, 10, 9, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1238 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1238 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1238 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1238 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1238 fzero fzero = refl
orth₃₉ₗ1238 fzero (fsuc fzero) = refl
orth₃₉ₗ1238 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1238 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1238 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1238 = line-bound≡ B₃₉ A₃₉ₗ1238 9 refl

--   叶 1239: 路径 (11, 10, 9, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1239 : Fin 3 → Fin 1
s₃₉ₗ1239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1240: 路径 (11, 10, 9, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1240 : Fin 3 → Fin 1
s₃₉ₗ1240 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1241: 路径 (11, 10, 9, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1241 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1241 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1241 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1241 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1241 fzero fzero = refl
orth₃₉ₗ1241 fzero (fsuc fzero) = refl
orth₃₉ₗ1241 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1241 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1241 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1241 = line-bound≡ B₃₉ A₃₉ₗ1241 9 refl

--   叶 1242: 路径 (11, 10, 9, 4, 3, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1242 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1242 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1242 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1242 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1242 fzero fzero = refl
orth₃₉ₗ1242 fzero (fsuc fzero) = refl
orth₃₉ₗ1242 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1242 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1242 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1242 = line-bound≡ B₃₉ A₃₉ₗ1242 9 refl

--   叶 1243: 路径 (11, 10, 9, 4, 3, 3), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1243 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1243 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1243 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1243 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1243 fzero fzero = refl
orth₃₉ₗ1243 fzero (fsuc fzero) = refl
orth₃₉ₗ1243 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1243 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1243 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1243 = line-bound≡ B₃₉ A₃₉ₗ1243 9 refl

--   叶 1244: 路径 (11, 10, 9, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1244 : Fin 3 → Fin 1
s₃₉ₗ1244 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1245: 路径 (11, 10, 9, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1245 : Fin 3 → Fin 1
s₃₉ₗ1245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1246: 路径 (11, 10, 9, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1246 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1246 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1246 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1246 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1246 fzero fzero = refl
orth₃₉ₗ1246 fzero (fsuc fzero) = refl
orth₃₉ₗ1246 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1246 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1246 = line-bound≡ B₃₉ A₃₉ₗ1246 9 refl

--   叶 1247: 路径 (11, 10, 9, 4, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1247 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1247 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1247 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1247 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1247 fzero fzero = refl
orth₃₉ₗ1247 fzero (fsuc fzero) = refl
orth₃₉ₗ1247 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1247 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1247 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1247 = line-bound≡ B₃₉ A₃₉ₗ1247 9 refl

--   叶 1248: 路径 (11, 10, 9, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1248 : Fin 3 → Fin 1
s₃₉ₗ1248 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1249: 路径 (11, 10, 9, 4, 4, 3, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1249 : Fin 3 → Fin 1
s₃₉ₗ1249 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1250: 路径 (11, 10, 9, 4, 4, 3, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1250 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1250 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1250 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1250 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1250 fzero fzero = refl
orth₃₉ₗ1250 fzero (fsuc fzero) = refl
orth₃₉ₗ1250 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1250 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1250 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1250 = line-bound≡ B₃₉ A₃₉ₗ1250 9 refl

--   叶 1251: 路径 (11, 10, 9, 4, 4, 3, 2), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1251 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1251 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1251 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1251 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1251 fzero fzero = refl
orth₃₉ₗ1251 fzero (fsuc fzero) = refl
orth₃₉ₗ1251 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1251 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1251 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1251 = line-bound≡ B₃₉ A₃₉ₗ1251 9 refl

--   叶 1252: 路径 (11, 10, 9, 4, 4, 3, 3), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1252 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1252 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1252 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1252 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1252 fzero fzero = refl
orth₃₉ₗ1252 fzero (fsuc fzero) = refl
orth₃₉ₗ1252 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1252 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1252 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1252 = line-bound≡ B₃₉ A₃₉ₗ1252 9 refl

--   叶 1253: 路径 (11, 10, 9, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1253 : Fin 3 → Fin 1
s₃₉ₗ1253 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1254: 路径 (11, 10, 9, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1254 : Fin 1 → Fin 1
s₃₉ₗ1254 = (λ { fzero → fzero })

--   叶 1255: 路径 (11, 10, 9, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1255 : Fin 1 → Fin 1
s₃₉ₗ1255 = (λ { fzero → fzero })

--   叶 1256: 路径 (11, 10, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1256 : Fin 3 → Fin 1
s₃₉ₗ1256 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1257: 路径 (11, 10, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1257 : Fin 3 → Fin 1
s₃₉ₗ1257 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1258: 路径 (11, 10, 9, 7, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1258 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1258 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1258 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1258 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1258 fzero fzero = refl
orth₃₉ₗ1258 fzero (fsuc fzero) = refl
orth₃₉ₗ1258 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1258 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1258 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1258 = line-bound≡ B₃₉ A₃₉ₗ1258 9 refl

--   叶 1259: 路径 (11, 10, 9, 7, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1259 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1259 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1259 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1259 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1259 fzero fzero = refl
orth₃₉ₗ1259 fzero (fsuc fzero) = refl
orth₃₉ₗ1259 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1259 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1259 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1259 = line-bound≡ B₃₉ A₃₉ₗ1259 9 refl

--   叶 1260: 路径 (11, 10, 9, 7, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1260 : Fin 3 → Fin 1
s₃₉ₗ1260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1261: 路径 (11, 10, 9, 7, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1261 : Fin 3 → Fin 1
s₃₉ₗ1261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1262: 路径 (11, 10, 9, 7, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1262 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1262 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1262 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1262 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1262 fzero fzero = refl
orth₃₉ₗ1262 fzero (fsuc fzero) = refl
orth₃₉ₗ1262 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1262 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1262 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1262 = line-bound≡ B₃₉ A₃₉ₗ1262 9 refl

--   叶 1263: 路径 (11, 10, 9, 7, 3, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1263 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1263 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1263 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1263 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1263 fzero fzero = refl
orth₃₉ₗ1263 fzero (fsuc fzero) = refl
orth₃₉ₗ1263 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1263 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1263 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1263 = line-bound≡ B₃₉ A₃₉ₗ1263 9 refl

--   叶 1264: 路径 (11, 10, 9, 7, 3, 3), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1264 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1264 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1264 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1264 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1264 fzero fzero = refl
orth₃₉ₗ1264 fzero (fsuc fzero) = refl
orth₃₉ₗ1264 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1264 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1264 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1264 = line-bound≡ B₃₉ A₃₉ₗ1264 9 refl

--   叶 1265: 路径 (11, 10, 9, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1265 : Fin 3 → Fin 1
s₃₉ₗ1265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1266: 路径 (11, 10, 9, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1266 : Fin 3 → Fin 1
s₃₉ₗ1266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1267: 路径 (11, 10, 9, 7, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1267 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1267 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1267 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1267 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1267 fzero fzero = refl
orth₃₉ₗ1267 fzero (fsuc fzero) = refl
orth₃₉ₗ1267 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1267 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1267 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1267 = line-bound≡ B₃₉ A₃₉ₗ1267 9 refl

--   叶 1268: 路径 (11, 10, 9, 7, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1268 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1268 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1268 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1268 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1268 fzero fzero = refl
orth₃₉ₗ1268 fzero (fsuc fzero) = refl
orth₃₉ₗ1268 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1268 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1268 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1268 = line-bound≡ B₃₉ A₃₉ₗ1268 9 refl

--   叶 1269: 路径 (11, 10, 9, 7, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1269 : Fin 3 → Fin 1
s₃₉ₗ1269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1270: 路径 (11, 10, 9, 7, 4, 3, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1270 : Fin 3 → Fin 1
s₃₉ₗ1270 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1271: 路径 (11, 10, 9, 7, 4, 3, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1271 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1271 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1271 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1271 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1271 fzero fzero = refl
orth₃₉ₗ1271 fzero (fsuc fzero) = refl
orth₃₉ₗ1271 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1271 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1271 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1271 = line-bound≡ B₃₉ A₃₉ₗ1271 9 refl

--   叶 1272: 路径 (11, 10, 9, 7, 4, 3, 2), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1272 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1272 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1272 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1272 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1272 fzero fzero = refl
orth₃₉ₗ1272 fzero (fsuc fzero) = refl
orth₃₉ₗ1272 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1272 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1272 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1272 = line-bound≡ B₃₉ A₃₉ₗ1272 9 refl

--   叶 1273: 路径 (11, 10, 9, 7, 4, 3, 3), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1273 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1273 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1273 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1273 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1273 fzero fzero = refl
orth₃₉ₗ1273 fzero (fsuc fzero) = refl
orth₃₉ₗ1273 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1273 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1273 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1273 = line-bound≡ B₃₉ A₃₉ₗ1273 9 refl

--   叶 1274: 路径 (11, 10, 9, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1274 : Fin 3 → Fin 1
s₃₉ₗ1274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1275: 路径 (11, 10, 9, 7, 4, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1275 : Fin 3 → Fin 1
s₃₉ₗ1275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1276: 路径 (11, 10, 9, 7, 4, 4, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1276 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1276 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1276 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1276 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1276 fzero fzero = refl
orth₃₉ₗ1276 fzero (fsuc fzero) = refl
orth₃₉ₗ1276 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1276 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1276 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1276 = line-bound≡ B₃₉ A₃₉ₗ1276 9 refl

--   叶 1277: 路径 (11, 10, 9, 7, 4, 4, 2), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1277 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1277 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1277 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1277 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1277 fzero fzero = refl
orth₃₉ₗ1277 fzero (fsuc fzero) = refl
orth₃₉ₗ1277 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1277 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1277 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1277 = line-bound≡ B₃₉ A₃₉ₗ1277 9 refl

--   叶 1278: 路径 (11, 10, 9, 7, 4, 4, 3, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1278 : Fin 3 → Fin 1
s₃₉ₗ1278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1279: 路径 (11, 10, 9, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1279 : Fin 3 → Fin 1
s₃₉ₗ1279 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1280: 路径 (11, 10, 9, 7, 4, 4, 3, 1, 1), 选格 [0, 7, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1280 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1280 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1280 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1280 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1280 fzero fzero = refl
orth₃₉ₗ1280 fzero (fsuc fzero) = refl
orth₃₉ₗ1280 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1280 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1280 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1280 = line-bound≡ B₃₉ A₃₉ₗ1280 9 refl

--   叶 1281: 路径 (11, 10, 9, 7, 4, 4, 3, 2), 选格 [1, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1281 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1281 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1281 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1281 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1281 fzero fzero = refl
orth₃₉ₗ1281 fzero (fsuc fzero) = refl
orth₃₉ₗ1281 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1281 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1281 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1281 = line-bound≡ B₃₉ A₃₉ₗ1281 9 refl

--   叶 1282: 路径 (11, 10, 9, 7, 4, 4, 3, 3), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1282 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1282 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1282 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1282 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1282 fzero fzero = refl
orth₃₉ₗ1282 fzero (fsuc fzero) = refl
orth₃₉ₗ1282 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1282 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1282 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1282 = line-bound≡ B₃₉ A₃₉ₗ1282 9 refl

--   叶 1283: 路径 (11, 10, 9, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1283 : Fin 3 → Fin 1
s₃₉ₗ1283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1284: 路径 (11, 10, 9, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1284 : Fin 1 → Fin 1
s₃₉ₗ1284 = (λ { fzero → fzero })

--   叶 1285: 路径 (11, 10, 9, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1285 : Fin 1 → Fin 1
s₃₉ₗ1285 = (λ { fzero → fzero })

--   叶 1286: 路径 (11, 10, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1286 : Fin 2 → Fin 1
s₃₉ₗ1286 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1287: 路径 (11, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1287 : Fin 3 → Fin 1
s₃₉ₗ1287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1288: 路径 (11, 10, 9, 8, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1288 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1288 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1288 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1288 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1288 fzero fzero = refl
orth₃₉ₗ1288 fzero (fsuc fzero) = refl
orth₃₉ₗ1288 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1288 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1288 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1288 = line-bound≡ B₃₉ A₃₉ₗ1288 9 refl

--   叶 1289: 路径 (11, 10, 9, 8, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1289 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1289 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1289 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1289 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1289 fzero fzero = refl
orth₃₉ₗ1289 fzero (fsuc fzero) = refl
orth₃₉ₗ1289 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1289 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1289 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1289 = line-bound≡ B₃₉ A₃₉ₗ1289 9 refl

--   叶 1290: 路径 (11, 10, 9, 8, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1290 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1290 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1290 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1290 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1290 fzero fzero = refl
orth₃₉ₗ1290 fzero (fsuc fzero) = refl
orth₃₉ₗ1290 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1290 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1290 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1290 = line-bound≡ B₃₉ A₃₉ₗ1290 9 refl

--   叶 1291: 路径 (11, 10, 9, 8, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1291 : Fin 3 → Fin 1
s₃₉ₗ1291 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1292: 路径 (11, 10, 9, 8, 4, 1), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1292 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1292 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1292 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1292 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1292 fzero fzero = refl
orth₃₉ₗ1292 fzero (fsuc fzero) = refl
orth₃₉ₗ1292 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1292 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1292 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1292 = line-bound≡ B₃₉ A₃₉ₗ1292 9 refl

--   叶 1293: 路径 (11, 10, 9, 8, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1293 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1293 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1293 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1293 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1293 fzero fzero = refl
orth₃₉ₗ1293 fzero (fsuc fzero) = refl
orth₃₉ₗ1293 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1293 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1293 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1293 = line-bound≡ B₃₉ A₃₉ₗ1293 9 refl

--   叶 1294: 路径 (11, 10, 9, 8, 4, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1294 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1294 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1294 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1294 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1294 fzero fzero = refl
orth₃₉ₗ1294 fzero (fsuc fzero) = refl
orth₃₉ₗ1294 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1294 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1294 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1294 = line-bound≡ B₃₉ A₃₉ₗ1294 9 refl

--   叶 1295: 路径 (11, 10, 9, 8, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1295 : Fin 3 → Fin 1
s₃₉ₗ1295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1296: 路径 (11, 10, 9, 8, 4, 4, 1), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1296 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1296 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1296 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1296 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1296 fzero fzero = refl
orth₃₉ₗ1296 fzero (fsuc fzero) = refl
orth₃₉ₗ1296 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1296 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1296 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1296 = line-bound≡ B₃₉ A₃₉ₗ1296 9 refl

--   叶 1297: 路径 (11, 10, 9, 8, 4, 4, 2), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1297 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1297 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1297 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1297 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1297 fzero fzero = refl
orth₃₉ₗ1297 fzero (fsuc fzero) = refl
orth₃₉ₗ1297 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1297 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1297 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1297 = line-bound≡ B₃₉ A₃₉ₗ1297 9 refl

--   叶 1298: 路径 (11, 10, 9, 8, 4, 4, 3), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1298 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1298 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1298 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1298 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1298 fzero fzero = refl
orth₃₉ₗ1298 fzero (fsuc fzero) = refl
orth₃₉ₗ1298 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1298 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1298 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1298 = line-bound≡ B₃₉ A₃₉ₗ1298 9 refl

--   叶 1299: 路径 (11, 10, 9, 8, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1299 : Fin 3 → Fin 1
s₃₉ₗ1299 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1300: 路径 (11, 10, 9, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1300 : Fin 1 → Fin 1
s₃₉ₗ1300 = (λ { fzero → fzero })

--   叶 1301: 路径 (11, 10, 9, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1301 : Fin 1 → Fin 1
s₃₉ₗ1301 = (λ { fzero → fzero })

--   叶 1302: 路径 (11, 10, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1302 : Fin 3 → Fin 1
s₃₉ₗ1302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1303: 路径 (11, 10, 9, 8, 7, 1), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1303 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1303 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1303 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1303 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1303 fzero fzero = refl
orth₃₉ₗ1303 fzero (fsuc fzero) = refl
orth₃₉ₗ1303 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1303 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1303 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1303 = line-bound≡ B₃₉ A₃₉ₗ1303 9 refl

--   叶 1304: 路径 (11, 10, 9, 8, 7, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1304 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1304 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1304 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1304 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1304 fzero fzero = refl
orth₃₉ₗ1304 fzero (fsuc fzero) = refl
orth₃₉ₗ1304 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1304 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1304 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1304 = line-bound≡ B₃₉ A₃₉ₗ1304 9 refl

--   叶 1305: 路径 (11, 10, 9, 8, 7, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1305 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1305 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1305 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1305 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1305 fzero fzero = refl
orth₃₉ₗ1305 fzero (fsuc fzero) = refl
orth₃₉ₗ1305 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1305 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1305 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1305 = line-bound≡ B₃₉ A₃₉ₗ1305 9 refl

--   叶 1306: 路径 (11, 10, 9, 8, 7, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1306 : Fin 3 → Fin 1
s₃₉ₗ1306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1307: 路径 (11, 10, 9, 8, 7, 4, 1), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1307 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1307 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1307 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1307 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1307 fzero fzero = refl
orth₃₉ₗ1307 fzero (fsuc fzero) = refl
orth₃₉ₗ1307 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1307 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1307 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1307 = line-bound≡ B₃₉ A₃₉ₗ1307 9 refl

--   叶 1308: 路径 (11, 10, 9, 8, 7, 4, 2), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1308 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1308 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1308 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1308 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1308 fzero fzero = refl
orth₃₉ₗ1308 fzero (fsuc fzero) = refl
orth₃₉ₗ1308 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1308 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1308 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1308 = line-bound≡ B₃₉ A₃₉ₗ1308 9 refl

--   叶 1309: 路径 (11, 10, 9, 8, 7, 4, 3), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1309 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1309 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1309 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1309 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1309 fzero fzero = refl
orth₃₉ₗ1309 fzero (fsuc fzero) = refl
orth₃₉ₗ1309 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1309 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1309 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1309 = line-bound≡ B₃₉ A₃₉ₗ1309 9 refl

--   叶 1310: 路径 (11, 10, 9, 8, 7, 4, 4, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1310 : Fin 3 → Fin 1
s₃₉ₗ1310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1311: 路径 (11, 10, 9, 8, 7, 4, 4, 1), 选格 [0, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1311 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1311 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1311 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1311 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1311 fzero fzero = refl
orth₃₉ₗ1311 fzero (fsuc fzero) = refl
orth₃₉ₗ1311 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1311 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1311 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1311 = line-bound≡ B₃₉ A₃₉ₗ1311 9 refl

--   叶 1312: 路径 (11, 10, 9, 8, 7, 4, 4, 2), 选格 [1, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1312 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1312 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1312 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1312 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1312 fzero fzero = refl
orth₃₉ₗ1312 fzero (fsuc fzero) = refl
orth₃₉ₗ1312 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1312 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1312 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1312 = line-bound≡ B₃₉ A₃₉ₗ1312 9 refl

--   叶 1313: 路径 (11, 10, 9, 8, 7, 4, 4, 3), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1313 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1313 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1313 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1313 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1313 fzero fzero = refl
orth₃₉ₗ1313 fzero (fsuc fzero) = refl
orth₃₉ₗ1313 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1313 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1313 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1313 = line-bound≡ B₃₉ A₃₉ₗ1313 9 refl

--   叶 1314: 路径 (11, 10, 9, 8, 7, 4, 4, 4), 选格 [5, 6, 7], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1314 : Fin 3 → Fin 1
s₃₉ₗ1314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1315: 路径 (11, 10, 9, 8, 7, 5), 选格 [5], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1315 : Fin 1 → Fin 1
s₃₉ₗ1315 = (λ { fzero → fzero })

--   叶 1316: 路径 (11, 10, 9, 8, 7, 6), 选格 [5], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1316 : Fin 1 → Fin 1
s₃₉ₗ1316 = (λ { fzero → fzero })

--   叶 1317: 路径 (11, 10, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1317 : Fin 2 → Fin 1
s₃₉ₗ1317 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1318: 路径 (11, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1318 : Fin 2 → Fin 1
s₃₉ₗ1318 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1319: 路径 (11, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1319 : Fin 2 → Fin 1
s₃₉ₗ1319 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1320: 路径 (11, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₉ₗ1320 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₉ₚ10 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1320 fzero fzero = refl
orth₃₉ₗ1320 fzero (fsuc fzero) = refl
orth₃₉ₗ1320 (fsuc fzero) fzero = refl
orth₃₉ₗ1320 (fsuc fzero) (fsuc fzero) = refl

--   叶 1321: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₃₉ₗ1321 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₉ₚ11 c k) ⊗ (ω₃₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1321 fzero fzero = refl
orth₃₉ₗ1321 fzero (fsuc fzero) = refl
orth₃₉ₗ1321 (fsuc fzero) fzero = refl
orth₃₉ₗ1321 (fsuc fzero) (fsuc fzero) = refl

sub₃₉k₁t₀ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))
sub₃₉k₁t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₃₉ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₉ₗ1321 10 hyp₃₉ₚ11 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₃₉ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₉ₗ1320 10 hyp₃₉ₚ10 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1319 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1318 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1317 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1316 (λ { fzero → refl }) ≤-refl)
                 , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1315 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , leaf 1 3 A₃₉ₗ1313 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1313 9 hyp₃₉ₗ1313 ≤-refl
                       , leaf 1 3 A₃₉ₗ1312 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1312 9 hyp₃₉ₗ1312 ≤-refl
                       , leaf 1 3 A₃₉ₗ1311 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1311 9 hyp₃₉ₗ1311 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1309 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1309 9 hyp₃₉ₗ1309 ≤-refl
                    , leaf 1 3 A₃₉ₗ1308 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1308 9 hyp₃₉ₗ1308 ≤-refl
                    , leaf 1 3 A₃₉ₗ1307 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1307 9 hyp₃₉ₗ1307 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1305 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1305 9 hyp₃₉ₗ1305 ≤-refl
                 , leaf 1 3 A₃₉ₗ1304 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1304 9 hyp₃₉ₗ1304 ≤-refl
                 , leaf 1 3 A₃₉ₗ1303 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1303 9 hyp₃₉ₗ1303 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1301 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1300 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1299 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1298 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1298 9 hyp₃₉ₗ1298 ≤-refl
                    , leaf 1 3 A₃₉ₗ1297 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1297 9 hyp₃₉ₗ1297 ≤-refl
                    , leaf 1 3 A₃₉ₗ1296 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1296 9 hyp₃₉ₗ1296 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1294 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1294 9 hyp₃₉ₗ1294 ≤-refl
                 , leaf 1 3 A₃₉ₗ1293 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1293 9 hyp₃₉ₗ1293 ≤-refl
                 , leaf 1 3 A₃₉ₗ1292 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1292 9 hyp₃₉ₗ1292 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1291 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1290 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1290 9 hyp₃₉ₗ1290 ≤-refl
              , leaf 1 3 A₃₉ₗ1289 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1289 9 hyp₃₉ₗ1289 ≤-refl
              , leaf 1 3 A₃₉ₗ1288 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1288 9 hyp₃₉ₗ1288 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1286 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1285 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1284 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1282 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1282 9 hyp₃₉ₗ1282 ≤-refl
                       , leaf 1 3 A₃₉ₗ1281 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1281 9 hyp₃₉ₗ1281 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (leaf 1 3 A₃₉ₗ1280 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1280 9 hyp₃₉ₗ1280 ≤-refl
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1279 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1277 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1277 9 hyp₃₉ₗ1277 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1276 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1276 9 hyp₃₉ₗ1276 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1273 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1273 9 hyp₃₉ₗ1273 ≤-refl
                    , leaf 1 3 A₃₉ₗ1272 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1272 9 hyp₃₉ₗ1272 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1271 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1271 9 hyp₃₉ₗ1271 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1270 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1268 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1268 9 hyp₃₉ₗ1268 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1267 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1267 9 hyp₃₉ₗ1267 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1264 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1264 9 hyp₃₉ₗ1264 ≤-refl
                 , leaf 1 3 A₃₉ₗ1263 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1263 9 hyp₃₉ₗ1263 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1262 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1262 9 hyp₃₉ₗ1262 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1259 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1259 9 hyp₃₉ₗ1259 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1258 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1258 9 hyp₃₉ₗ1258 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1257 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1256 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1255 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1254 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1253 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1252 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1252 9 hyp₃₉ₗ1252 ≤-refl
                    , leaf 1 3 A₃₉ₗ1251 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1251 9 hyp₃₉ₗ1251 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1250 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1250 9 hyp₃₉ₗ1250 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1249 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1248 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1247 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1247 9 hyp₃₉ₗ1247 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1246 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1246 9 hyp₃₉ₗ1246 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1244 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1243 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1243 9 hyp₃₉ₗ1243 ≤-refl
                 , leaf 1 3 A₃₉ₗ1242 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1242 9 hyp₃₉ₗ1242 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1241 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1241 9 hyp₃₉ₗ1241 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1240 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1238 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1238 9 hyp₃₉ₗ1238 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1237 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1237 9 hyp₃₉ₗ1237 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1235 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1234 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1234 9 hyp₃₉ₗ1234 ≤-refl
              , leaf 1 3 A₃₉ₗ1233 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1233 9 hyp₃₉ₗ1233 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1232 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1232 9 hyp₃₉ₗ1232 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1229 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1229 9 hyp₃₉ₗ1229 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1228 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1228 9 hyp₃₉ₗ1228 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1225 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1224 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1223 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1222 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1221 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1220 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1220 9 hyp₃₉ₗ1220 ≤-refl
                    , leaf 1 3 A₃₉ₗ1219 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1219 9 hyp₃₉ₗ1219 ≤-refl
                    , leaf 1 3 A₃₉ₗ1218 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1218 9 hyp₃₉ₗ1218 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1217 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1216 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1216 9 hyp₃₉ₗ1216 ≤-refl
                 , leaf 1 3 A₃₉ₗ1215 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1215 9 hyp₃₉ₗ1215 ≤-refl
                 , leaf 1 3 A₃₉ₗ1214 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1214 9 hyp₃₉ₗ1214 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1212 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1212 9 hyp₃₉ₗ1212 ≤-refl
              , leaf 1 3 A₃₉ₗ1211 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1211 9 hyp₃₉ₗ1211 ≤-refl
              , leaf 1 3 A₃₉ₗ1210 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1210 9 hyp₃₉ₗ1210 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1208 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1207 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1206 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ1205 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1205 9 hyp₃₉ₗ1205 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1204 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1204 9 hyp₃₉ₗ1204 ≤-refl
                    , leaf 1 3 A₃₉ₗ1203 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1203 9 hyp₃₉ₗ1203 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1201 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1201 9 hyp₃₉ₗ1201 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1199 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1199 9 hyp₃₉ₗ1199 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1198 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1198 9 hyp₃₉ₗ1198 ≤-refl
                 , leaf 1 3 A₃₉ₗ1197 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1197 9 hyp₃₉ₗ1197 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1195 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1195 9 hyp₃₉ₗ1195 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1193 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1193 9 hyp₃₉ₗ1193 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1192 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1192 9 hyp₃₉ₗ1192 ≤-refl
              , leaf 1 3 A₃₉ₗ1191 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1191 9 hyp₃₉ₗ1191 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1189 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1189 9 hyp₃₉ₗ1189 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1187 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1186 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1185 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1183 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1183 9 hyp₃₉ₗ1183 ≤-refl
                    , leaf 1 3 A₃₉ₗ1182 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1182 9 hyp₃₉ₗ1182 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1181 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1181 9 hyp₃₉ₗ1181 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1178 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1178 9 hyp₃₉ₗ1178 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1177 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1177 9 hyp₃₉ₗ1177 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1174 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1174 9 hyp₃₉ₗ1174 ≤-refl
                 , leaf 1 3 A₃₉ₗ1173 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1173 9 hyp₃₉ₗ1173 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1172 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1172 9 hyp₃₉ₗ1172 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1169 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1169 9 hyp₃₉ₗ1169 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1168 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1168 9 hyp₃₉ₗ1168 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1165 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1165 9 hyp₃₉ₗ1165 ≤-refl
              , leaf 1 3 A₃₉ₗ1164 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1164 9 hyp₃₉ₗ1164 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1163 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1163 9 hyp₃₉ₗ1163 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1160 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1160 9 hyp₃₉ₗ1160 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1159 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1159 9 hyp₃₉ₗ1159 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1156 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1155 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1154 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1153 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1153 9 hyp₃₉ₗ1153 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1152 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1152 9 hyp₃₉ₗ1152 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1151 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1151 9 hyp₃₉ₗ1151 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1148 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1148 9 hyp₃₉ₗ1148 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1145 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1145 9 hyp₃₉ₗ1145 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1144 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1144 9 hyp₃₉ₗ1144 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1141 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1141 9 hyp₃₉ₗ1141 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1138 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1138 9 hyp₃₉ₗ1138 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1137 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1137 9 hyp₃₉ₗ1137 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1136 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1136 9 hyp₃₉ₗ1136 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1133 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1133 9 hyp₃₉ₗ1133 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1131 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1130 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1130 9 hyp₃₉ₗ1130 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1129 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1129 9 hyp₃₉ₗ1129 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1126 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1126 9 hyp₃₉ₗ1126 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1123 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1123 9 hyp₃₉ₗ1123 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1122 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1122 9 hyp₃₉ₗ1122 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1121 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1121 9 hyp₃₉ₗ1121 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1118 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1118 9 hyp₃₉ₗ1118 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1115 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1115 9 hyp₃₉ₗ1115 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1114 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1114 9 hyp₃₉ₗ1114 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1111 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1111 9 hyp₃₉ₗ1111 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1105 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1104 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1103 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1102 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1102 9 hyp₃₉ₗ1102 ≤-refl
                       , leaf 1 3 A₃₉ₗ1101 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1101 9 hyp₃₉ₗ1101 ≤-refl
                       , leaf 1 3 A₃₉ₗ1100 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1100 9 hyp₃₉ₗ1100 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1099 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1098 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1098 9 hyp₃₉ₗ1098 ≤-refl
                    , leaf 1 3 A₃₉ₗ1097 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1097 9 hyp₃₉ₗ1097 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1096 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1095 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1095 9 hyp₃₉ₗ1095 ≤-refl
                    , leaf 1 3 A₃₉ₗ1094 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1094 9 hyp₃₉ₗ1094 ≤-refl
                    , leaf 1 3 A₃₉ₗ1093 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1093 9 hyp₃₉ₗ1093 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1092 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1091 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1091 9 hyp₃₉ₗ1091 ≤-refl
                 , leaf 1 3 A₃₉ₗ1090 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1090 9 hyp₃₉ₗ1090 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1089 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1088 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1088 9 hyp₃₉ₗ1088 ≤-refl
                 , leaf 1 3 A₃₉ₗ1087 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1087 9 hyp₃₉ₗ1087 ≤-refl
                 , leaf 1 3 A₃₉ₗ1086 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1086 9 hyp₃₉ₗ1086 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1085 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1084 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1084 9 hyp₃₉ₗ1084 ≤-refl
              , leaf 1 3 A₃₉ₗ1083 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1083 9 hyp₃₉ₗ1083 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1082 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1081 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1080 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1079 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1078 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1078 9 hyp₃₉ₗ1078 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1077 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1077 9 hyp₃₉ₗ1077 ≤-refl
                       , leaf 1 3 A₃₉ₗ1076 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1076 9 hyp₃₉ₗ1076 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1075 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1074 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1074 9 hyp₃₉ₗ1074 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1073 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1072 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1072 9 hyp₃₉ₗ1072 ≤-refl
                    , leaf 1 3 A₃₉ₗ1071 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1071 9 hyp₃₉ₗ1071 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1070 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1069 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1069 9 hyp₃₉ₗ1069 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1068 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1067 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1067 9 hyp₃₉ₗ1067 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1066 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1066 9 hyp₃₉ₗ1066 ≤-refl
                    , leaf 1 3 A₃₉ₗ1065 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1065 9 hyp₃₉ₗ1065 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1064 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1063 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1063 9 hyp₃₉ₗ1063 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1062 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1061 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1061 9 hyp₃₉ₗ1061 ≤-refl
                 , leaf 1 3 A₃₉ₗ1060 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1060 9 hyp₃₉ₗ1060 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1059 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1058 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1058 9 hyp₃₉ₗ1058 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1057 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1056 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1056 9 hyp₃₉ₗ1056 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1055 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1055 9 hyp₃₉ₗ1055 ≤-refl
                 , leaf 1 3 A₃₉ₗ1054 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1054 9 hyp₃₉ₗ1054 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1053 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1052 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1052 9 hyp₃₉ₗ1052 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1051 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1050 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1050 9 hyp₃₉ₗ1050 ≤-refl
              , leaf 1 3 A₃₉ₗ1049 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1049 9 hyp₃₉ₗ1049 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1048 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1047 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1047 9 hyp₃₉ₗ1047 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1046 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1045 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1044 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1043 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1042 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1041 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1041 9 hyp₃₉ₗ1041 ≤-refl
                    , leaf 1 3 A₃₉ₗ1040 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1040 9 hyp₃₉ₗ1040 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1039 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1039 9 hyp₃₉ₗ1039 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1038 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1037 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1036 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1036 9 hyp₃₉ₗ1036 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1035 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1035 9 hyp₃₉ₗ1035 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1034 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1033 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1032 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1032 9 hyp₃₉ₗ1032 ≤-refl
                 , leaf 1 3 A₃₉ₗ1031 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1031 9 hyp₃₉ₗ1031 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1030 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1030 9 hyp₃₉ₗ1030 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1029 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1028 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1027 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1027 9 hyp₃₉ₗ1027 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1026 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1026 9 hyp₃₉ₗ1026 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1025 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1024 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1023 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1023 9 hyp₃₉ₗ1023 ≤-refl
              , leaf 1 3 A₃₉ₗ1022 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1022 9 hyp₃₉ₗ1022 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1021 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1021 9 hyp₃₉ₗ1021 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1020 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1019 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1018 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1018 9 hyp₃₉ₗ1018 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1017 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1017 9 hyp₃₉ₗ1017 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1016 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1015 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1014 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1013 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1012 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 6 A₃₉ₗ1011 (M₃₉ₗ1011) (M₃₉ₗ1011-inj) orth₃₉ₗ1011 6 hyp₃₉ₗ1011 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1010 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1010 9 hyp₃₉ₗ1010 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1009 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1009 9 hyp₃₉ₗ1009 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1008 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1007 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1006 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1006 9 hyp₃₉ₗ1006 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1005 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1004 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1003 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1003 9 hyp₃₉ₗ1003 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1002 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1002 9 hyp₃₉ₗ1002 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1001 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1000 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ999 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ999 9 hyp₃₉ₗ999 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ998 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ997 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ996 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ995 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ995 9 hyp₃₉ₗ995 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ994 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ994 9 hyp₃₉ₗ994 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ993 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ992 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ991 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ991 9 hyp₃₉ₗ991 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ990 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ989 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ988 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ988 9 hyp₃₉ₗ988 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ987 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ987 9 hyp₃₉ₗ987 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ986 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ985 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ984 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ984 9 hyp₃₉ₗ984 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ983 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ982 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ981 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ981 9 hyp₃₉ₗ981 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ980 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ980 9 hyp₃₉ₗ980 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ979 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ978 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ977 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ977 9 hyp₃₉ₗ977 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ976 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ975 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ974 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ973 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ973 9 hyp₃₉ₗ973 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ972 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ972 9 hyp₃₉ₗ972 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ971 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ970 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ969 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ969 9 hyp₃₉ₗ969 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ968 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ967 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ966 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ966 9 hyp₃₉ₗ966 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ965 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ965 9 hyp₃₉ₗ965 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ964 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ963 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ962 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ962 9 hyp₃₉ₗ962 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ961 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ960 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ959 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ959 9 hyp₃₉ₗ959 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ958 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ958 9 hyp₃₉ₗ958 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ957 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ956 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ955 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ955 9 hyp₃₉ₗ955 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ954 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ953 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ952 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ951 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ950 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ949 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ948 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ947 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ947 9 hyp₃₉ₗ947 ≤-refl
                    , leaf 1 3 A₃₉ₗ946 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ946 9 hyp₃₉ₗ946 ≤-refl
                    , leaf 1 3 A₃₉ₗ945 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ945 9 hyp₃₉ₗ945 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ944 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ943 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ943 9 hyp₃₉ₗ943 ≤-refl
                 , leaf 1 3 A₃₉ₗ942 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ942 9 hyp₃₉ₗ942 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ941 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ940 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ940 9 hyp₃₉ₗ940 ≤-refl
                 , leaf 1 3 A₃₉ₗ939 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ939 9 hyp₃₉ₗ939 ≤-refl
                 , leaf 1 3 A₃₉ₗ938 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ938 9 hyp₃₉ₗ938 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ937 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ936 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ936 9 hyp₃₉ₗ936 ≤-refl
              , leaf 1 3 A₃₉ₗ935 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ935 9 hyp₃₉ₗ935 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ934 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ933 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ933 9 hyp₃₉ₗ933 ≤-refl
              , leaf 1 3 A₃₉ₗ932 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ932 9 hyp₃₉ₗ932 ≤-refl
              , leaf 1 3 A₃₉ₗ931 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ931 9 hyp₃₉ₗ931 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ930 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ929 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ929 9 hyp₃₉ₗ929 ≤-refl
           , leaf 1 3 A₃₉ₗ928 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ928 9 hyp₃₉ₗ928 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ927 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ926 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ925 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ924 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ923 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ923 9 hyp₃₉ₗ923 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ922 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ922 9 hyp₃₉ₗ922 ≤-refl
                    , leaf 1 3 A₃₉ₗ921 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ921 9 hyp₃₉ₗ921 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ920 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ919 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ919 9 hyp₃₉ₗ919 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ918 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ917 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ917 9 hyp₃₉ₗ917 ≤-refl
                 , leaf 1 3 A₃₉ₗ916 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ916 9 hyp₃₉ₗ916 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ915 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ914 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ914 9 hyp₃₉ₗ914 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ913 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ912 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ912 9 hyp₃₉ₗ912 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ911 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ911 9 hyp₃₉ₗ911 ≤-refl
                 , leaf 1 3 A₃₉ₗ910 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ910 9 hyp₃₉ₗ910 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ909 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ908 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ908 9 hyp₃₉ₗ908 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ907 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ906 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ906 9 hyp₃₉ₗ906 ≤-refl
              , leaf 1 3 A₃₉ₗ905 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ905 9 hyp₃₉ₗ905 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ904 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ903 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ903 9 hyp₃₉ₗ903 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ902 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ901 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ901 9 hyp₃₉ₗ901 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ900 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ900 9 hyp₃₉ₗ900 ≤-refl
              , leaf 1 3 A₃₉ₗ899 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ899 9 hyp₃₉ₗ899 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ898 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ897 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ897 9 hyp₃₉ₗ897 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ896 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ895 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ895 9 hyp₃₉ₗ895 ≤-refl
           , leaf 1 3 A₃₉ₗ894 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ894 9 hyp₃₉ₗ894 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ893 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₉ₗ892 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ892 9 hyp₃₉ₗ892 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ891 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ890 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ889 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ888 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ887 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ886 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ886 9 hyp₃₉ₗ886 ≤-refl
                 , leaf 1 3 A₃₉ₗ885 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ885 9 hyp₃₉ₗ885 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ884 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ884 9 hyp₃₉ₗ884 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ883 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ882 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ881 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ881 9 hyp₃₉ₗ881 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ880 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ880 9 hyp₃₉ₗ880 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ879 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ878 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ877 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ877 9 hyp₃₉ₗ877 ≤-refl
              , leaf 1 3 A₃₉ₗ876 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ876 9 hyp₃₉ₗ876 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ875 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ875 9 hyp₃₉ₗ875 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ874 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ873 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ872 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ872 9 hyp₃₉ₗ872 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ871 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ871 9 hyp₃₉ₗ871 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ870 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ869 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ868 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ868 9 hyp₃₉ₗ868 ≤-refl
           , leaf 1 3 A₃₉ₗ867 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ867 9 hyp₃₉ₗ867 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ866 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ866 9 hyp₃₉ₗ866 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ865 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ864 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₉ₗ863 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ863 9 hyp₃₉ₗ863 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ862 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ862 9 hyp₃₉ₗ862 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ861 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ860 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ859 (λ { fzero → refl }) ≤-refl)
     , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ858 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ857 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ856 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ855 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ855 9 hyp₃₉ₗ855 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ854 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ854 9 hyp₃₉ₗ854 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ853 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ852 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ851 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ851 9 hyp₃₉ₗ851 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ850 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ849 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ848 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ848 9 hyp₃₉ₗ848 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ847 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ847 9 hyp₃₉ₗ847 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ846 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ845 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ844 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ844 9 hyp₃₉ₗ844 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ843 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ842 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ841 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ841 9 hyp₃₉ₗ841 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ840 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ840 9 hyp₃₉ₗ840 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ839 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ838 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ837 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ837 9 hyp₃₉ₗ837 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ836 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ835 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ834 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ833 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ833 9 hyp₃₉ₗ833 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ832 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ832 9 hyp₃₉ₗ832 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ831 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ830 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ829 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ829 9 hyp₃₉ₗ829 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ828 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ827 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ826 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ826 9 hyp₃₉ₗ826 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ825 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ825 9 hyp₃₉ₗ825 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ824 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ823 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ822 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ822 9 hyp₃₉ₗ822 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ821 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ820 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ819 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ819 9 hyp₃₉ₗ819 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ818 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ818 9 hyp₃₉ₗ818 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ817 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ816 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ815 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ815 9 hyp₃₉ₗ815 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ814 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ813 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ812 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ811 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ811 9 hyp₃₉ₗ811 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ810 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ810 9 hyp₃₉ₗ810 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ809 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ808 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ807 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ807 9 hyp₃₉ₗ807 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ806 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ805 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ804 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ804 9 hyp₃₉ₗ804 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ803 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ803 9 hyp₃₉ₗ803 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ802 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ801 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ800 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ800 9 hyp₃₉ₗ800 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ799 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ798 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ797 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ797 9 hyp₃₉ₗ797 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ796 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ796 9 hyp₃₉ₗ796 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ795 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ794 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ793 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ793 9 hyp₃₉ₗ793 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ792 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ791 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

