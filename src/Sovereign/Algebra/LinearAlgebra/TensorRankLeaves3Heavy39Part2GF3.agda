{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39Part2GF3
-- M55 重条目分册 39 的树的第 2 部分（914 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy39DataGF3; 主模块 TensorRankLeaves3Heavy39GF3 把各部分接回去并给出 V₃₉-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39Part2GF3 where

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
-- 树的第 2 部分: 914 片叶子, 1 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (12), 914 片叶子
--   叶 1322: 路径 (12, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1322 : Fin 3 → Fin 1
s₃₉ₗ1322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1323: 路径 (12, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1323 : Fin 3 → Fin 1
s₃₉ₗ1323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1324: 路径 (12, 1, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1324 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1324 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1324 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1324 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1324 fzero fzero = refl
orth₃₉ₗ1324 fzero (fsuc fzero) = refl
orth₃₉ₗ1324 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1324 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1324 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1324 = line-bound≡ B₃₉ A₃₉ₗ1324 9 refl

--   叶 1325: 路径 (12, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1325 : Fin 3 → Fin 1
s₃₉ₗ1325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1326: 路径 (12, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1326 : Fin 3 → Fin 1
s₃₉ₗ1326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1327: 路径 (12, 2, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1327 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1327 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1327 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1327 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1327 fzero fzero = refl
orth₃₉ₗ1327 fzero (fsuc fzero) = refl
orth₃₉ₗ1327 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1327 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1327 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1327 = line-bound≡ B₃₉ A₃₉ₗ1327 9 refl

--   叶 1328: 路径 (12, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1328 : Fin 3 → Fin 1
s₃₉ₗ1328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1329: 路径 (12, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1329 : Fin 3 → Fin 1
s₃₉ₗ1329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1330: 路径 (12, 2, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1330 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1330 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1330 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1330 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1330 fzero fzero = refl
orth₃₉ₗ1330 fzero (fsuc fzero) = refl
orth₃₉ₗ1330 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1330 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1330 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1330 = line-bound≡ B₃₉ A₃₉ₗ1330 9 refl

--   叶 1331: 路径 (12, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1331 : Fin 3 → Fin 1
s₃₉ₗ1331 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1332: 路径 (12, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1332 : Fin 3 → Fin 1
s₃₉ₗ1332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1333: 路径 (12, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1333 : Fin 3 → Fin 1
s₃₉ₗ1333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1334: 路径 (12, 3, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1334 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1334 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1334 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1334 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1334 fzero fzero = refl
orth₃₉ₗ1334 fzero (fsuc fzero) = refl
orth₃₉ₗ1334 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1334 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1334 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1334 = line-bound≡ B₃₉ A₃₉ₗ1334 9 refl

--   叶 1335: 路径 (12, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1335 : Fin 3 → Fin 1
s₃₉ₗ1335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1336: 路径 (12, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1336 : Fin 3 → Fin 1
s₃₉ₗ1336 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1337: 路径 (12, 3, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1337 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1337 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1337 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1337 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1337 fzero fzero = refl
orth₃₉ₗ1337 fzero (fsuc fzero) = refl
orth₃₉ₗ1337 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1337 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1337 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1337 = line-bound≡ B₃₉ A₃₉ₗ1337 9 refl

--   叶 1338: 路径 (12, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1338 : Fin 3 → Fin 1
s₃₉ₗ1338 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1339: 路径 (12, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1339 : Fin 3 → Fin 1
s₃₉ₗ1339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1340: 路径 (12, 3, 2, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1340 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1340 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1340 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1340 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1340 fzero fzero = refl
orth₃₉ₗ1340 fzero (fsuc fzero) = refl
orth₃₉ₗ1340 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1340 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1340 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1340 = line-bound≡ B₃₉ A₃₉ₗ1340 9 refl

--   叶 1341: 路径 (12, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1341 : Fin 3 → Fin 1
s₃₉ₗ1341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1342: 路径 (12, 3, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1342 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1342 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1342 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1342 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1342 fzero fzero = refl
orth₃₉ₗ1342 fzero (fsuc fzero) = refl
orth₃₉ₗ1342 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1342 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1342 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1342 = line-bound≡ B₃₉ A₃₉ₗ1342 9 refl

--   叶 1343: 路径 (12, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1343 : Fin 3 → Fin 1
s₃₉ₗ1343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1344: 路径 (12, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1344 : Fin 3 → Fin 1
s₃₉ₗ1344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1345: 路径 (12, 4, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1345 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1345 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1345 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1345 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1345 fzero fzero = refl
orth₃₉ₗ1345 fzero (fsuc fzero) = refl
orth₃₉ₗ1345 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1345 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1345 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1345 = line-bound≡ B₃₉ A₃₉ₗ1345 9 refl

--   叶 1346: 路径 (12, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1346 : Fin 3 → Fin 1
s₃₉ₗ1346 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1347: 路径 (12, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1347 : Fin 3 → Fin 1
s₃₉ₗ1347 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1348: 路径 (12, 4, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1348 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1348 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1348 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1348 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1348 fzero fzero = refl
orth₃₉ₗ1348 fzero (fsuc fzero) = refl
orth₃₉ₗ1348 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1348 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1348 = line-bound≡ B₃₉ A₃₉ₗ1348 9 refl

--   叶 1349: 路径 (12, 4, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1349 : Fin 3 → Fin 1
s₃₉ₗ1349 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1350: 路径 (12, 4, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1350 : Fin 3 → Fin 1
s₃₉ₗ1350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1351: 路径 (12, 4, 2, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1351 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1351 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1351 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1351 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1351 fzero fzero = refl
orth₃₉ₗ1351 fzero (fsuc fzero) = refl
orth₃₉ₗ1351 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1351 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1351 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1351 = line-bound≡ B₃₉ A₃₉ₗ1351 9 refl

--   叶 1352: 路径 (12, 4, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1352 : Fin 3 → Fin 1
s₃₉ₗ1352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1353: 路径 (12, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1353 : Fin 3 → Fin 1
s₃₉ₗ1353 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1354: 路径 (12, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1354 : Fin 3 → Fin 1
s₃₉ₗ1354 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1355: 路径 (12, 4, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1355 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1355 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1355 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1355 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1355 fzero fzero = refl
orth₃₉ₗ1355 fzero (fsuc fzero) = refl
orth₃₉ₗ1355 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1355 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1355 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1355 = line-bound≡ B₃₉ A₃₉ₗ1355 9 refl

--   叶 1356: 路径 (12, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1356 : Fin 3 → Fin 1
s₃₉ₗ1356 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1357: 路径 (12, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1357 : Fin 3 → Fin 1
s₃₉ₗ1357 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1358: 路径 (12, 4, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1358 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1358 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1358 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1358 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1358 fzero fzero = refl
orth₃₉ₗ1358 fzero (fsuc fzero) = refl
orth₃₉ₗ1358 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1358 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1358 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1358 = line-bound≡ B₃₉ A₃₉ₗ1358 9 refl

--   叶 1359: 路径 (12, 4, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1359 : Fin 3 → Fin 1
s₃₉ₗ1359 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1360: 路径 (12, 4, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1360 : Fin 3 → Fin 1
s₃₉ₗ1360 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1361: 路径 (12, 4, 3, 2, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1361 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1361 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1361 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1361 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1361 fzero fzero = refl
orth₃₉ₗ1361 fzero (fsuc fzero) = refl
orth₃₉ₗ1361 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1361 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1361 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1361 = line-bound≡ B₃₉ A₃₉ₗ1361 9 refl

--   叶 1362: 路径 (12, 4, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1362 : Fin 3 → Fin 1
s₃₉ₗ1362 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1363: 路径 (12, 4, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1363 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1363 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1363 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1363 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1363 fzero fzero = refl
orth₃₉ₗ1363 fzero (fsuc fzero) = refl
orth₃₉ₗ1363 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1363 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1363 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1363 = line-bound≡ B₃₉ A₃₉ₗ1363 9 refl

--   叶 1364: 路径 (12, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1364 : Fin 3 → Fin 1
s₃₉ₗ1364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1365: 路径 (12, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1365 : Fin 3 → Fin 1
s₃₉ₗ1365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1366: 路径 (12, 4, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1366 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1366 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1366 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1366 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1366 fzero fzero = refl
orth₃₉ₗ1366 fzero (fsuc fzero) = refl
orth₃₉ₗ1366 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1366 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1366 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1366 = line-bound≡ B₃₉ A₃₉ₗ1366 9 refl

--   叶 1367: 路径 (12, 4, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1367 : Fin 3 → Fin 1
s₃₉ₗ1367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1368: 路径 (12, 4, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1368 : Fin 3 → Fin 1
s₃₉ₗ1368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1369: 路径 (12, 4, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1369 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1369 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1369 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1369 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1369 fzero fzero = refl
orth₃₉ₗ1369 fzero (fsuc fzero) = refl
orth₃₉ₗ1369 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1369 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1369 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1369 = line-bound≡ B₃₉ A₃₉ₗ1369 9 refl

--   叶 1370: 路径 (12, 4, 4, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1370 : Fin 3 → Fin 1
s₃₉ₗ1370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1371: 路径 (12, 4, 4, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1371 : Fin 3 → Fin 1
s₃₉ₗ1371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1372: 路径 (12, 4, 4, 2, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1372 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1372 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1372 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1372 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1372 fzero fzero = refl
orth₃₉ₗ1372 fzero (fsuc fzero) = refl
orth₃₉ₗ1372 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1372 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1372 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1372 = line-bound≡ B₃₉ A₃₉ₗ1372 9 refl

--   叶 1373: 路径 (12, 4, 4, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1373 : Fin 3 → Fin 1
s₃₉ₗ1373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1374: 路径 (12, 4, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1374 : Fin 3 → Fin 1
s₃₉ₗ1374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1375: 路径 (12, 4, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1375 : Fin 3 → Fin 1
s₃₉ₗ1375 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1376: 路径 (12, 4, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1376 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1376 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1376 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1376 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1376 fzero fzero = refl
orth₃₉ₗ1376 fzero (fsuc fzero) = refl
orth₃₉ₗ1376 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1376 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1376 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1376 = line-bound≡ B₃₉ A₃₉ₗ1376 9 refl

--   叶 1377: 路径 (12, 4, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1377 : Fin 3 → Fin 1
s₃₉ₗ1377 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1378: 路径 (12, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1378 : Fin 3 → Fin 1
s₃₉ₗ1378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1379: 路径 (12, 4, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1379 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1379 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1379 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1379 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1379 fzero fzero = refl
orth₃₉ₗ1379 fzero (fsuc fzero) = refl
orth₃₉ₗ1379 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1379 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1379 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1379 = line-bound≡ B₃₉ A₃₉ₗ1379 9 refl

--   叶 1380: 路径 (12, 4, 4, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1380 : Fin 3 → Fin 1
s₃₉ₗ1380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1381: 路径 (12, 4, 4, 3, 2, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1381 : Fin 3 → Fin 1
s₃₉ₗ1381 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1382: 路径 (12, 4, 4, 3, 2, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1382 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1382 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1382 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1382 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1382 fzero fzero = refl
orth₃₉ₗ1382 fzero (fsuc fzero) = refl
orth₃₉ₗ1382 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1382 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1382 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1382 = line-bound≡ B₃₉ A₃₉ₗ1382 9 refl

--   叶 1383: 路径 (12, 4, 4, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1383 : Fin 3 → Fin 1
s₃₉ₗ1383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1384: 路径 (12, 4, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1384 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1384 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1384 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1384 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1384 fzero fzero = refl
orth₃₉ₗ1384 fzero (fsuc fzero) = refl
orth₃₉ₗ1384 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1384 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1384 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1384 = line-bound≡ B₃₉ A₃₉ₗ1384 9 refl

--   叶 1385: 路径 (12, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1385 : Fin 3 → Fin 1
s₃₉ₗ1385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1386: 路径 (12, 5), 选格 [1], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1386 : Fin 1 → Fin 1
s₃₉ₗ1386 = (λ { fzero → fzero })

--   叶 1387: 路径 (12, 6), 选格 [1], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1387 : Fin 1 → Fin 1
s₃₉ₗ1387 = (λ { fzero → fzero })

--   叶 1388: 路径 (12, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1388 : Fin 3 → Fin 1
s₃₉ₗ1388 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1389: 路径 (12, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1389 : Fin 3 → Fin 1
s₃₉ₗ1389 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1390: 路径 (12, 7, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1390 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1390 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1390 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1390 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1390 fzero fzero = refl
orth₃₉ₗ1390 fzero (fsuc fzero) = refl
orth₃₉ₗ1390 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1390 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1390 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1390 = line-bound≡ B₃₉ A₃₉ₗ1390 9 refl

--   叶 1391: 路径 (12, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1391 : Fin 3 → Fin 1
s₃₉ₗ1391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1392: 路径 (12, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1392 : Fin 3 → Fin 1
s₃₉ₗ1392 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1393: 路径 (12, 7, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1393 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1393 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1393 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1393 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1393 fzero fzero = refl
orth₃₉ₗ1393 fzero (fsuc fzero) = refl
orth₃₉ₗ1393 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1393 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1393 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1393 = line-bound≡ B₃₉ A₃₉ₗ1393 9 refl

--   叶 1394: 路径 (12, 7, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1394 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1394 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1394 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1394 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1394 fzero fzero = refl
orth₃₉ₗ1394 fzero (fsuc fzero) = refl
orth₃₉ₗ1394 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1394 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1394 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1394 = line-bound≡ B₃₉ A₃₉ₗ1394 9 refl

--   叶 1395: 路径 (12, 7, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1395 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1395 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1395 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1395 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1395 fzero fzero = refl
orth₃₉ₗ1395 fzero (fsuc fzero) = refl
orth₃₉ₗ1395 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1395 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1395 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1395 = line-bound≡ B₃₉ A₃₉ₗ1395 9 refl

--   叶 1396: 路径 (12, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1396 : Fin 3 → Fin 1
s₃₉ₗ1396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1397: 路径 (12, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1397 : Fin 3 → Fin 1
s₃₉ₗ1397 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1398: 路径 (12, 7, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1398 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1398 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1398 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1398 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1398 fzero fzero = refl
orth₃₉ₗ1398 fzero (fsuc fzero) = refl
orth₃₉ₗ1398 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1398 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1398 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1398 = line-bound≡ B₃₉ A₃₉ₗ1398 9 refl

--   叶 1399: 路径 (12, 7, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1399 : Fin 3 → Fin 1
s₃₉ₗ1399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1400: 路径 (12, 7, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1400 : Fin 3 → Fin 1
s₃₉ₗ1400 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1401: 路径 (12, 7, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1401 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1401 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1401 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1401 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1401 fzero fzero = refl
orth₃₉ₗ1401 fzero (fsuc fzero) = refl
orth₃₉ₗ1401 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1401 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1401 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1401 = line-bound≡ B₃₉ A₃₉ₗ1401 9 refl

--   叶 1402: 路径 (12, 7, 4, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1402 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1402 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1402 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1402 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1402 fzero fzero = refl
orth₃₉ₗ1402 fzero (fsuc fzero) = refl
orth₃₉ₗ1402 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1402 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1402 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1402 = line-bound≡ B₃₉ A₃₉ₗ1402 9 refl

--   叶 1403: 路径 (12, 7, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1403 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1403 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1403 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1403 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1403 fzero fzero = refl
orth₃₉ₗ1403 fzero (fsuc fzero) = refl
orth₃₉ₗ1403 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1403 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1403 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1403 = line-bound≡ B₃₉ A₃₉ₗ1403 9 refl

--   叶 1404: 路径 (12, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1404 : Fin 3 → Fin 1
s₃₉ₗ1404 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1405: 路径 (12, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1405 : Fin 3 → Fin 1
s₃₉ₗ1405 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1406: 路径 (12, 7, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1406 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1406 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1406 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1406 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1406 fzero fzero = refl
orth₃₉ₗ1406 fzero (fsuc fzero) = refl
orth₃₉ₗ1406 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1406 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1406 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1406 = line-bound≡ B₃₉ A₃₉ₗ1406 9 refl

--   叶 1407: 路径 (12, 7, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1407 : Fin 3 → Fin 1
s₃₉ₗ1407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1408: 路径 (12, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1408 : Fin 3 → Fin 1
s₃₉ₗ1408 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1409: 路径 (12, 7, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1409 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1409 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1409 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1409 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1409 fzero fzero = refl
orth₃₉ₗ1409 fzero (fsuc fzero) = refl
orth₃₉ₗ1409 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1409 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1409 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1409 = line-bound≡ B₃₉ A₃₉ₗ1409 9 refl

--   叶 1410: 路径 (12, 7, 4, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1410 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1410 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1410 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1410 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1410 fzero fzero = refl
orth₃₉ₗ1410 fzero (fsuc fzero) = refl
orth₃₉ₗ1410 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1410 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1410 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1410 = line-bound≡ B₃₉ A₃₉ₗ1410 9 refl

--   叶 1411: 路径 (12, 7, 4, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1411 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1411 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1411 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1411 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1411 fzero fzero = refl
orth₃₉ₗ1411 fzero (fsuc fzero) = refl
orth₃₉ₗ1411 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1411 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1411 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1411 = line-bound≡ B₃₉ A₃₉ₗ1411 9 refl

--   叶 1412: 路径 (12, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1412 : Fin 3 → Fin 1
s₃₉ₗ1412 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1413: 路径 (12, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1413 : Fin 1 → Fin 1
s₃₉ₗ1413 = (λ { fzero → fzero })

--   叶 1414: 路径 (12, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1414 : Fin 1 → Fin 1
s₃₉ₗ1414 = (λ { fzero → fzero })

--   叶 1415: 路径 (12, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1415 : Fin 2 → Fin 1
s₃₉ₗ1415 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1416: 路径 (12, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1416 : Fin 3 → Fin 1
s₃₉ₗ1416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1417: 路径 (12, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1417 : Fin 3 → Fin 1
s₃₉ₗ1417 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1418: 路径 (12, 8, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1418 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1418 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1418 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1418 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1418 fzero fzero = refl
orth₃₉ₗ1418 fzero (fsuc fzero) = refl
orth₃₉ₗ1418 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1418 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1418 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1418 = line-bound≡ B₃₉ A₃₉ₗ1418 9 refl

--   叶 1419: 路径 (12, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1419 : Fin 3 → Fin 1
s₃₉ₗ1419 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1420: 路径 (12, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1420 : Fin 3 → Fin 1
s₃₉ₗ1420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1421: 路径 (12, 8, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1421 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1421 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1421 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1421 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1421 fzero fzero = refl
orth₃₉ₗ1421 fzero (fsuc fzero) = refl
orth₃₉ₗ1421 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1421 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1421 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1421 = line-bound≡ B₃₉ A₃₉ₗ1421 9 refl

--   叶 1422: 路径 (12, 8, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1422 : Fin 3 → Fin 1
s₃₉ₗ1422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1423: 路径 (12, 8, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1423 : Fin 3 → Fin 1
s₃₉ₗ1423 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1424: 路径 (12, 8, 2, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1424 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1424 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1424 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1424 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1424 fzero fzero = refl
orth₃₉ₗ1424 fzero (fsuc fzero) = refl
orth₃₉ₗ1424 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1424 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1424 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1424 = line-bound≡ B₃₉ A₃₉ₗ1424 9 refl

--   叶 1425: 路径 (12, 8, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1425 : Fin 3 → Fin 1
s₃₉ₗ1425 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1426: 路径 (12, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1426 : Fin 3 → Fin 1
s₃₉ₗ1426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1427: 路径 (12, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1427 : Fin 3 → Fin 1
s₃₉ₗ1427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1428: 路径 (12, 8, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1428 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1428 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1428 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1428 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1428 fzero fzero = refl
orth₃₉ₗ1428 fzero (fsuc fzero) = refl
orth₃₉ₗ1428 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1428 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1428 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1428 = line-bound≡ B₃₉ A₃₉ₗ1428 9 refl

--   叶 1429: 路径 (12, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1429 : Fin 3 → Fin 1
s₃₉ₗ1429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1430: 路径 (12, 8, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1430 : Fin 3 → Fin 1
s₃₉ₗ1430 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1431: 路径 (12, 8, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1431 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1431 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1431 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1431 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1431 fzero fzero = refl
orth₃₉ₗ1431 fzero (fsuc fzero) = refl
orth₃₉ₗ1431 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1431 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1431 = line-bound≡ B₃₉ A₃₉ₗ1431 9 refl

--   叶 1432: 路径 (12, 8, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1432 : Fin 3 → Fin 1
s₃₉ₗ1432 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1433: 路径 (12, 8, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1433 : Fin 3 → Fin 1
s₃₉ₗ1433 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1434: 路径 (12, 8, 3, 2, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1434 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1434 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1434 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1434 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1434 fzero fzero = refl
orth₃₉ₗ1434 fzero (fsuc fzero) = refl
orth₃₉ₗ1434 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1434 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1434 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1434 = line-bound≡ B₃₉ A₃₉ₗ1434 9 refl

--   叶 1435: 路径 (12, 8, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1435 : Fin 3 → Fin 1
s₃₉ₗ1435 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1436: 路径 (12, 8, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1436 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1436 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1436 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1436 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1436 fzero fzero = refl
orth₃₉ₗ1436 fzero (fsuc fzero) = refl
orth₃₉ₗ1436 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1436 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1436 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1436 = line-bound≡ B₃₉ A₃₉ₗ1436 9 refl

--   叶 1437: 路径 (12, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1437 : Fin 3 → Fin 1
s₃₉ₗ1437 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1438: 路径 (12, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1438 : Fin 3 → Fin 1
s₃₉ₗ1438 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1439: 路径 (12, 8, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1439 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1439 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1439 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1439 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1439 fzero fzero = refl
orth₃₉ₗ1439 fzero (fsuc fzero) = refl
orth₃₉ₗ1439 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1439 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1439 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1439 = line-bound≡ B₃₉ A₃₉ₗ1439 9 refl

--   叶 1440: 路径 (12, 8, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1440 : Fin 3 → Fin 1
s₃₉ₗ1440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1441: 路径 (12, 8, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1441 : Fin 3 → Fin 1
s₃₉ₗ1441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1442: 路径 (12, 8, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1442 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1442 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1442 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1442 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1442 fzero fzero = refl
orth₃₉ₗ1442 fzero (fsuc fzero) = refl
orth₃₉ₗ1442 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1442 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1442 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1442 = line-bound≡ B₃₉ A₃₉ₗ1442 9 refl

--   叶 1443: 路径 (12, 8, 4, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1443 : Fin 3 → Fin 1
s₃₉ₗ1443 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1444: 路径 (12, 8, 4, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1444 : Fin 3 → Fin 1
s₃₉ₗ1444 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1445: 路径 (12, 8, 4, 2, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1445 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1445 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1445 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1445 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1445 fzero fzero = refl
orth₃₉ₗ1445 fzero (fsuc fzero) = refl
orth₃₉ₗ1445 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1445 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1445 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1445 = line-bound≡ B₃₉ A₃₉ₗ1445 9 refl

--   叶 1446: 路径 (12, 8, 4, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1446 : Fin 3 → Fin 1
s₃₉ₗ1446 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1447: 路径 (12, 8, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1447 : Fin 3 → Fin 1
s₃₉ₗ1447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1448: 路径 (12, 8, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1448 : Fin 3 → Fin 1
s₃₉ₗ1448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1449: 路径 (12, 8, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1449 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1449 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1449 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1449 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1449 fzero fzero = refl
orth₃₉ₗ1449 fzero (fsuc fzero) = refl
orth₃₉ₗ1449 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1449 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1449 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1449 = line-bound≡ B₃₉ A₃₉ₗ1449 9 refl

--   叶 1450: 路径 (12, 8, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1450 : Fin 3 → Fin 1
s₃₉ₗ1450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1451: 路径 (12, 8, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1451 : Fin 3 → Fin 1
s₃₉ₗ1451 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1452: 路径 (12, 8, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1452 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1452 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1452 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1452 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1452 fzero fzero = refl
orth₃₉ₗ1452 fzero (fsuc fzero) = refl
orth₃₉ₗ1452 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1452 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1452 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1452 = line-bound≡ B₃₉ A₃₉ₗ1452 9 refl

--   叶 1453: 路径 (12, 8, 4, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1453 : Fin 3 → Fin 1
s₃₉ₗ1453 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1454: 路径 (12, 8, 4, 3, 2, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1454 : Fin 3 → Fin 1
s₃₉ₗ1454 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1455: 路径 (12, 8, 4, 3, 2, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1455 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1455 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1455 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1455 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1455 fzero fzero = refl
orth₃₉ₗ1455 fzero (fsuc fzero) = refl
orth₃₉ₗ1455 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1455 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1455 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1455 = line-bound≡ B₃₉ A₃₉ₗ1455 9 refl

--   叶 1456: 路径 (12, 8, 4, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1456 : Fin 3 → Fin 1
s₃₉ₗ1456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1457: 路径 (12, 8, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1457 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1457 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1457 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1457 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1457 fzero fzero = refl
orth₃₉ₗ1457 fzero (fsuc fzero) = refl
orth₃₉ₗ1457 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1457 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1457 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1457 = line-bound≡ B₃₉ A₃₉ₗ1457 9 refl

--   叶 1458: 路径 (12, 8, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1458 : Fin 3 → Fin 1
s₃₉ₗ1458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1459: 路径 (12, 8, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1459 : Fin 3 → Fin 1
s₃₉ₗ1459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1460: 路径 (12, 8, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1460 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1460 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1460 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1460 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1460 fzero fzero = refl
orth₃₉ₗ1460 fzero (fsuc fzero) = refl
orth₃₉ₗ1460 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1460 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1460 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1460 = line-bound≡ B₃₉ A₃₉ₗ1460 9 refl

--   叶 1461: 路径 (12, 8, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1461 : Fin 3 → Fin 1
s₃₉ₗ1461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1462: 路径 (12, 8, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1462 : Fin 3 → Fin 1
s₃₉ₗ1462 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1463: 路径 (12, 8, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1463 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1463 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1463 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1463 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1463 fzero fzero = refl
orth₃₉ₗ1463 fzero (fsuc fzero) = refl
orth₃₉ₗ1463 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1463 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1463 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1463 = line-bound≡ B₃₉ A₃₉ₗ1463 9 refl

--   叶 1464: 路径 (12, 8, 4, 4, 2, 2), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₃₉ₗ1464 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1464 fzero = vec₃ T₂ T₀ T₁
M₃₉ₗ1464 : Fin 6 → Fin 6
M₃₉ₗ1464 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₃₉ₗ1464 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₉ₗ1464 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₃₉ₗ1464 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₃₉ₗ1464 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₃₉ₗ1464 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₃₉ₗ1464 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₃₉ₗ1464 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₃₉ₗ1464 q)) k)) ≡ T₀
orth₃₉ₗ1464 fzero fzero = refl
orth₃₉ₗ1464 fzero (fsuc fzero) = refl
orth₃₉ₗ1464 fzero (fsuc (fsuc fzero)) = refl
orth₃₉ₗ1464 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₃₉ₗ1464 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₃₉ₗ1464 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₃₉ₗ1464-inj : ∀ q q′ → M₃₉ₗ1464 q ≡ M₃₉ₗ1464 q′ → q ≡ q′
M₃₉ₗ1464-inj fzero fzero refl = refl
M₃₉ₗ1464-inj fzero (fsuc fzero) ()
M₃₉ₗ1464-inj fzero (fsuc (fsuc fzero)) ()
M₃₉ₗ1464-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1464-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1464-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1464-inj (fsuc fzero) fzero ()
M₃₉ₗ1464-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₉ₗ1464-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₉ₗ1464-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1464-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1464-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1464-inj (fsuc (fsuc fzero)) fzero ()
M₃₉ₗ1464-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₉ₗ1464-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₉ₗ1464-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1464-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1464-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1464-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₃₉ₗ1464 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1464 c k) ⊗ (T₃₉ k y z))) r → 6 ≤ r
hyp₃₉ₗ1464 = line-bound≡ B₃₉ A₃₉ₗ1464 6 refl

--   叶 1465: 路径 (12, 8, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1465 : Fin 3 → Fin 1
s₃₉ₗ1465 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1466: 路径 (12, 8, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1466 : Fin 3 → Fin 1
s₃₉ₗ1466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1467: 路径 (12, 8, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1467 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1467 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1467 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1467 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1467 fzero fzero = refl
orth₃₉ₗ1467 fzero (fsuc fzero) = refl
orth₃₉ₗ1467 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1467 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1467 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1467 = line-bound≡ B₃₉ A₃₉ₗ1467 9 refl

--   叶 1468: 路径 (12, 8, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1468 : Fin 3 → Fin 1
s₃₉ₗ1468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1469: 路径 (12, 8, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1469 : Fin 3 → Fin 1
s₃₉ₗ1469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1470: 路径 (12, 8, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1470 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1470 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1470 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1470 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1470 fzero fzero = refl
orth₃₉ₗ1470 fzero (fsuc fzero) = refl
orth₃₉ₗ1470 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1470 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1470 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1470 = line-bound≡ B₃₉ A₃₉ₗ1470 9 refl

--   叶 1471: 路径 (12, 8, 4, 4, 3, 2, 2), 选格 [0, 1, 2, 3, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₃₉ₗ1471 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1471 fzero = vec₃ T₂ T₀ T₁
M₃₉ₗ1471 : Fin 6 → Fin 7
M₃₉ₗ1471 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₃₉ₗ1471 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₃₉ₗ1471 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₉ₗ1471 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₃₉ₗ1471 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₃₉ₗ1471 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₃₉ₗ1471 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₃₉ₗ1471 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (M₃₉ₗ1471 q)) k)) ≡ T₀
orth₃₉ₗ1471 fzero fzero = refl
orth₃₉ₗ1471 fzero (fsuc fzero) = refl
orth₃₉ₗ1471 fzero (fsuc (fsuc fzero)) = refl
orth₃₉ₗ1471 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₃₉ₗ1471 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₃₉ₗ1471 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₃₉ₗ1471-inj : ∀ q q′ → M₃₉ₗ1471 q ≡ M₃₉ₗ1471 q′ → q ≡ q′
M₃₉ₗ1471-inj fzero fzero refl = refl
M₃₉ₗ1471-inj fzero (fsuc fzero) ()
M₃₉ₗ1471-inj fzero (fsuc (fsuc fzero)) ()
M₃₉ₗ1471-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1471-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1471-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1471-inj (fsuc fzero) fzero ()
M₃₉ₗ1471-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₉ₗ1471-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₉ₗ1471-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1471-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1471-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1471-inj (fsuc (fsuc fzero)) fzero ()
M₃₉ₗ1471-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₉ₗ1471-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₉ₗ1471-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1471-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1471-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ1471-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₃₉ₗ1471 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1471 c k) ⊗ (T₃₉ k y z))) r → 6 ≤ r
hyp₃₉ₗ1471 = line-bound≡ B₃₉ A₃₉ₗ1471 6 refl

--   叶 1472: 路径 (12, 8, 4, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1472 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1472 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1472 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1472 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1472 fzero fzero = refl
orth₃₉ₗ1472 fzero (fsuc fzero) = refl
orth₃₉ₗ1472 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1472 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1472 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1472 = line-bound≡ B₃₉ A₃₉ₗ1472 9 refl

--   叶 1473: 路径 (12, 8, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1473 : Fin 3 → Fin 1
s₃₉ₗ1473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1474: 路径 (12, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1474 : Fin 1 → Fin 1
s₃₉ₗ1474 = (λ { fzero → fzero })

--   叶 1475: 路径 (12, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1475 : Fin 1 → Fin 1
s₃₉ₗ1475 = (λ { fzero → fzero })

--   叶 1476: 路径 (12, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1476 : Fin 3 → Fin 1
s₃₉ₗ1476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1477: 路径 (12, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1477 : Fin 3 → Fin 1
s₃₉ₗ1477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1478: 路径 (12, 8, 7, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1478 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1478 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1478 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1478 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1478 fzero fzero = refl
orth₃₉ₗ1478 fzero (fsuc fzero) = refl
orth₃₉ₗ1478 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1478 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1478 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1478 = line-bound≡ B₃₉ A₃₉ₗ1478 9 refl

--   叶 1479: 路径 (12, 8, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1479 : Fin 3 → Fin 1
s₃₉ₗ1479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1480: 路径 (12, 8, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1480 : Fin 3 → Fin 1
s₃₉ₗ1480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1481: 路径 (12, 8, 7, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1481 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1481 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1481 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1481 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1481 fzero fzero = refl
orth₃₉ₗ1481 fzero (fsuc fzero) = refl
orth₃₉ₗ1481 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1481 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1481 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1481 = line-bound≡ B₃₉ A₃₉ₗ1481 9 refl

--   叶 1482: 路径 (12, 8, 7, 2, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1482 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1482 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1482 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1482 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1482 fzero fzero = refl
orth₃₉ₗ1482 fzero (fsuc fzero) = refl
orth₃₉ₗ1482 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1482 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1482 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1482 = line-bound≡ B₃₉ A₃₉ₗ1482 9 refl

--   叶 1483: 路径 (12, 8, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1483 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1483 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1483 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1483 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1483 fzero fzero = refl
orth₃₉ₗ1483 fzero (fsuc fzero) = refl
orth₃₉ₗ1483 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1483 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1483 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1483 = line-bound≡ B₃₉ A₃₉ₗ1483 9 refl

--   叶 1484: 路径 (12, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1484 : Fin 3 → Fin 1
s₃₉ₗ1484 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1485: 路径 (12, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1485 : Fin 3 → Fin 1
s₃₉ₗ1485 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1486: 路径 (12, 8, 7, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1486 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1486 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1486 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1486 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1486 fzero fzero = refl
orth₃₉ₗ1486 fzero (fsuc fzero) = refl
orth₃₉ₗ1486 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1486 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1486 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1486 = line-bound≡ B₃₉ A₃₉ₗ1486 9 refl

--   叶 1487: 路径 (12, 8, 7, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1487 : Fin 3 → Fin 1
s₃₉ₗ1487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1488: 路径 (12, 8, 7, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1488 : Fin 3 → Fin 1
s₃₉ₗ1488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1489: 路径 (12, 8, 7, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1489 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1489 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1489 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1489 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1489 fzero fzero = refl
orth₃₉ₗ1489 fzero (fsuc fzero) = refl
orth₃₉ₗ1489 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1489 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1489 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1489 = line-bound≡ B₃₉ A₃₉ₗ1489 9 refl

--   叶 1490: 路径 (12, 8, 7, 4, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1490 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1490 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1490 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1490 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1490 fzero fzero = refl
orth₃₉ₗ1490 fzero (fsuc fzero) = refl
orth₃₉ₗ1490 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1490 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1490 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1490 = line-bound≡ B₃₉ A₃₉ₗ1490 9 refl

--   叶 1491: 路径 (12, 8, 7, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1491 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1491 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1491 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1491 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1491 fzero fzero = refl
orth₃₉ₗ1491 fzero (fsuc fzero) = refl
orth₃₉ₗ1491 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1491 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1491 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1491 = line-bound≡ B₃₉ A₃₉ₗ1491 9 refl

--   叶 1492: 路径 (12, 8, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1492 : Fin 3 → Fin 1
s₃₉ₗ1492 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1493: 路径 (12, 8, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1493 : Fin 3 → Fin 1
s₃₉ₗ1493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1494: 路径 (12, 8, 7, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1494 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1494 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1494 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1494 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1494 fzero fzero = refl
orth₃₉ₗ1494 fzero (fsuc fzero) = refl
orth₃₉ₗ1494 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1494 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1494 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1494 = line-bound≡ B₃₉ A₃₉ₗ1494 9 refl

--   叶 1495: 路径 (12, 8, 7, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1495 : Fin 3 → Fin 1
s₃₉ₗ1495 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1496: 路径 (12, 8, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1496 : Fin 3 → Fin 1
s₃₉ₗ1496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1497: 路径 (12, 8, 7, 4, 4, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1497 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1497 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1497 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1497 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1497 fzero fzero = refl
orth₃₉ₗ1497 fzero (fsuc fzero) = refl
orth₃₉ₗ1497 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1497 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1497 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1497 = line-bound≡ B₃₉ A₃₉ₗ1497 9 refl

--   叶 1498: 路径 (12, 8, 7, 4, 4, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1498 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1498 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1498 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1498 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1498 fzero fzero = refl
orth₃₉ₗ1498 fzero (fsuc fzero) = refl
orth₃₉ₗ1498 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1498 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1498 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1498 = line-bound≡ B₃₉ A₃₉ₗ1498 9 refl

--   叶 1499: 路径 (12, 8, 7, 4, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1499 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1499 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1499 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1499 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1499 fzero fzero = refl
orth₃₉ₗ1499 fzero (fsuc fzero) = refl
orth₃₉ₗ1499 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1499 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1499 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1499 = line-bound≡ B₃₉ A₃₉ₗ1499 9 refl

--   叶 1500: 路径 (12, 8, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1500 : Fin 3 → Fin 1
s₃₉ₗ1500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1501: 路径 (12, 8, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1501 : Fin 1 → Fin 1
s₃₉ₗ1501 = (λ { fzero → fzero })

--   叶 1502: 路径 (12, 8, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1502 : Fin 1 → Fin 1
s₃₉ₗ1502 = (λ { fzero → fzero })

--   叶 1503: 路径 (12, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1503 : Fin 2 → Fin 1
s₃₉ₗ1503 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1504: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1504 : Fin 2 → Fin 1
s₃₉ₗ1504 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1505: 路径 (12, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1505 : Fin 3 → Fin 1
s₃₉ₗ1505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1506: 路径 (12, 9, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1506 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1506 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1506 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1506 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1506 fzero fzero = refl
orth₃₉ₗ1506 fzero (fsuc fzero) = refl
orth₃₉ₗ1506 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1506 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1506 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1506 = line-bound≡ B₃₉ A₃₉ₗ1506 9 refl

--   叶 1507: 路径 (12, 9, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1507 : Fin 3 → Fin 1
s₃₉ₗ1507 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1508: 路径 (12, 9, 2, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1508 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1508 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1508 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1508 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1508 fzero fzero = refl
orth₃₉ₗ1508 fzero (fsuc fzero) = refl
orth₃₉ₗ1508 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1508 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1508 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1508 = line-bound≡ B₃₉ A₃₉ₗ1508 9 refl

--   叶 1509: 路径 (12, 9, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1509 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1509 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1509 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1509 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1509 fzero fzero = refl
orth₃₉ₗ1509 fzero (fsuc fzero) = refl
orth₃₉ₗ1509 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1509 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1509 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1509 = line-bound≡ B₃₉ A₃₉ₗ1509 9 refl

--   叶 1510: 路径 (12, 9, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1510 : Fin 3 → Fin 1
s₃₉ₗ1510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1511: 路径 (12, 9, 3, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1511 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1511 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1511 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1511 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1511 fzero fzero = refl
orth₃₉ₗ1511 fzero (fsuc fzero) = refl
orth₃₉ₗ1511 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1511 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1511 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1511 = line-bound≡ B₃₉ A₃₉ₗ1511 9 refl

--   叶 1512: 路径 (12, 9, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1512 : Fin 3 → Fin 1
s₃₉ₗ1512 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1513: 路径 (12, 9, 3, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1513 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1513 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1513 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1513 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1513 fzero fzero = refl
orth₃₉ₗ1513 fzero (fsuc fzero) = refl
orth₃₉ₗ1513 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1513 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1513 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1513 = line-bound≡ B₃₉ A₃₉ₗ1513 9 refl

--   叶 1514: 路径 (12, 9, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1514 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1514 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1514 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1514 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1514 fzero fzero = refl
orth₃₉ₗ1514 fzero (fsuc fzero) = refl
orth₃₉ₗ1514 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1514 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1514 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1514 = line-bound≡ B₃₉ A₃₉ₗ1514 9 refl

--   叶 1515: 路径 (12, 9, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1515 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1515 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1515 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1515 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1515 fzero fzero = refl
orth₃₉ₗ1515 fzero (fsuc fzero) = refl
orth₃₉ₗ1515 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1515 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1515 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1515 = line-bound≡ B₃₉ A₃₉ₗ1515 9 refl

--   叶 1516: 路径 (12, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1516 : Fin 3 → Fin 1
s₃₉ₗ1516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1517: 路径 (12, 9, 4, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1517 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1517 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1517 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1517 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1517 fzero fzero = refl
orth₃₉ₗ1517 fzero (fsuc fzero) = refl
orth₃₉ₗ1517 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1517 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1517 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1517 = line-bound≡ B₃₉ A₃₉ₗ1517 9 refl

--   叶 1518: 路径 (12, 9, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1518 : Fin 3 → Fin 1
s₃₉ₗ1518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1519: 路径 (12, 9, 4, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1519 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1519 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1519 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1519 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1519 fzero fzero = refl
orth₃₉ₗ1519 fzero (fsuc fzero) = refl
orth₃₉ₗ1519 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1519 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1519 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1519 = line-bound≡ B₃₉ A₃₉ₗ1519 9 refl

--   叶 1520: 路径 (12, 9, 4, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1520 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1520 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1520 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1520 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1520 fzero fzero = refl
orth₃₉ₗ1520 fzero (fsuc fzero) = refl
orth₃₉ₗ1520 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1520 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1520 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1520 = line-bound≡ B₃₉ A₃₉ₗ1520 9 refl

--   叶 1521: 路径 (12, 9, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1521 : Fin 3 → Fin 1
s₃₉ₗ1521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1522: 路径 (12, 9, 4, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1522 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1522 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1522 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1522 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1522 fzero fzero = refl
orth₃₉ₗ1522 fzero (fsuc fzero) = refl
orth₃₉ₗ1522 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1522 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1522 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1522 = line-bound≡ B₃₉ A₃₉ₗ1522 9 refl

--   叶 1523: 路径 (12, 9, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1523 : Fin 3 → Fin 1
s₃₉ₗ1523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1524: 路径 (12, 9, 4, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1524 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1524 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1524 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1524 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1524 fzero fzero = refl
orth₃₉ₗ1524 fzero (fsuc fzero) = refl
orth₃₉ₗ1524 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1524 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1524 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1524 = line-bound≡ B₃₉ A₃₉ₗ1524 9 refl

--   叶 1525: 路径 (12, 9, 4, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1525 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1525 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1525 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1525 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1525 fzero fzero = refl
orth₃₉ₗ1525 fzero (fsuc fzero) = refl
orth₃₉ₗ1525 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1525 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1525 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1525 = line-bound≡ B₃₉ A₃₉ₗ1525 9 refl

--   叶 1526: 路径 (12, 9, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1526 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1526 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1526 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1526 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1526 fzero fzero = refl
orth₃₉ₗ1526 fzero (fsuc fzero) = refl
orth₃₉ₗ1526 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1526 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1526 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1526 = line-bound≡ B₃₉ A₃₉ₗ1526 9 refl

--   叶 1527: 路径 (12, 9, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1527 : Fin 3 → Fin 1
s₃₉ₗ1527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1528: 路径 (12, 9, 4, 4, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1528 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1528 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1528 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1528 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1528 fzero fzero = refl
orth₃₉ₗ1528 fzero (fsuc fzero) = refl
orth₃₉ₗ1528 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1528 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1528 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1528 = line-bound≡ B₃₉ A₃₉ₗ1528 9 refl

--   叶 1529: 路径 (12, 9, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1529 : Fin 3 → Fin 1
s₃₉ₗ1529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1530: 路径 (12, 9, 4, 4, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1530 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1530 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1530 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1530 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1530 fzero fzero = refl
orth₃₉ₗ1530 fzero (fsuc fzero) = refl
orth₃₉ₗ1530 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1530 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1530 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1530 = line-bound≡ B₃₉ A₃₉ₗ1530 9 refl

--   叶 1531: 路径 (12, 9, 4, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1531 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1531 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1531 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1531 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1531 fzero fzero = refl
orth₃₉ₗ1531 fzero (fsuc fzero) = refl
orth₃₉ₗ1531 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1531 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1531 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1531 = line-bound≡ B₃₉ A₃₉ₗ1531 9 refl

--   叶 1532: 路径 (12, 9, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1532 : Fin 3 → Fin 1
s₃₉ₗ1532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1533: 路径 (12, 9, 4, 4, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1533 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1533 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1533 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1533 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1533 fzero fzero = refl
orth₃₉ₗ1533 fzero (fsuc fzero) = refl
orth₃₉ₗ1533 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1533 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1533 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1533 = line-bound≡ B₃₉ A₃₉ₗ1533 9 refl

--   叶 1534: 路径 (12, 9, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1534 : Fin 3 → Fin 1
s₃₉ₗ1534 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1535: 路径 (12, 9, 4, 4, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1535 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1535 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1535 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1535 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1535 fzero fzero = refl
orth₃₉ₗ1535 fzero (fsuc fzero) = refl
orth₃₉ₗ1535 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1535 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1535 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1535 = line-bound≡ B₃₉ A₃₉ₗ1535 9 refl

--   叶 1536: 路径 (12, 9, 4, 4, 3, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1536 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1536 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1536 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1536 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1536 fzero fzero = refl
orth₃₉ₗ1536 fzero (fsuc fzero) = refl
orth₃₉ₗ1536 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1536 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1536 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1536 = line-bound≡ B₃₉ A₃₉ₗ1536 9 refl

--   叶 1537: 路径 (12, 9, 4, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1537 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1537 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1537 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1537 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1537 fzero fzero = refl
orth₃₉ₗ1537 fzero (fsuc fzero) = refl
orth₃₉ₗ1537 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1537 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1537 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1537 = line-bound≡ B₃₉ A₃₉ₗ1537 9 refl

--   叶 1538: 路径 (12, 9, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1538 : Fin 3 → Fin 1
s₃₉ₗ1538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1539: 路径 (12, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1539 : Fin 1 → Fin 1
s₃₉ₗ1539 = (λ { fzero → fzero })

--   叶 1540: 路径 (12, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1540 : Fin 1 → Fin 1
s₃₉ₗ1540 = (λ { fzero → fzero })

--   叶 1541: 路径 (12, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1541 : Fin 3 → Fin 1
s₃₉ₗ1541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1542: 路径 (12, 9, 7, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1542 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1542 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1542 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1542 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1542 fzero fzero = refl
orth₃₉ₗ1542 fzero (fsuc fzero) = refl
orth₃₉ₗ1542 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1542 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1542 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1542 = line-bound≡ B₃₉ A₃₉ₗ1542 9 refl

--   叶 1543: 路径 (12, 9, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1543 : Fin 3 → Fin 1
s₃₉ₗ1543 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1544: 路径 (12, 9, 7, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1544 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1544 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1544 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1544 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1544 fzero fzero = refl
orth₃₉ₗ1544 fzero (fsuc fzero) = refl
orth₃₉ₗ1544 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1544 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1544 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1544 = line-bound≡ B₃₉ A₃₉ₗ1544 9 refl

--   叶 1545: 路径 (12, 9, 7, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1545 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1545 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1545 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1545 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1545 fzero fzero = refl
orth₃₉ₗ1545 fzero (fsuc fzero) = refl
orth₃₉ₗ1545 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1545 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1545 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1545 = line-bound≡ B₃₉ A₃₉ₗ1545 9 refl

--   叶 1546: 路径 (12, 9, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1546 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1546 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1546 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1546 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1546 fzero fzero = refl
orth₃₉ₗ1546 fzero (fsuc fzero) = refl
orth₃₉ₗ1546 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1546 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1546 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1546 = line-bound≡ B₃₉ A₃₉ₗ1546 9 refl

--   叶 1547: 路径 (12, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1547 : Fin 3 → Fin 1
s₃₉ₗ1547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1548: 路径 (12, 9, 7, 4, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1548 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1548 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1548 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1548 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1548 fzero fzero = refl
orth₃₉ₗ1548 fzero (fsuc fzero) = refl
orth₃₉ₗ1548 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1548 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1548 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1548 = line-bound≡ B₃₉ A₃₉ₗ1548 9 refl

--   叶 1549: 路径 (12, 9, 7, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1549 : Fin 3 → Fin 1
s₃₉ₗ1549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1550: 路径 (12, 9, 7, 4, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1550 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1550 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1550 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1550 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1550 fzero fzero = refl
orth₃₉ₗ1550 fzero (fsuc fzero) = refl
orth₃₉ₗ1550 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1550 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1550 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1550 = line-bound≡ B₃₉ A₃₉ₗ1550 9 refl

--   叶 1551: 路径 (12, 9, 7, 4, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1551 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1551 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1551 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1551 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1551 fzero fzero = refl
orth₃₉ₗ1551 fzero (fsuc fzero) = refl
orth₃₉ₗ1551 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1551 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1551 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1551 = line-bound≡ B₃₉ A₃₉ₗ1551 9 refl

--   叶 1552: 路径 (12, 9, 7, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1552 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1552 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1552 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1552 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1552 fzero fzero = refl
orth₃₉ₗ1552 fzero (fsuc fzero) = refl
orth₃₉ₗ1552 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1552 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1552 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1552 = line-bound≡ B₃₉ A₃₉ₗ1552 9 refl

--   叶 1553: 路径 (12, 9, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1553 : Fin 3 → Fin 1
s₃₉ₗ1553 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1554: 路径 (12, 9, 7, 4, 4, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1554 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1554 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1554 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1554 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1554 fzero fzero = refl
orth₃₉ₗ1554 fzero (fsuc fzero) = refl
orth₃₉ₗ1554 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1554 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1554 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1554 = line-bound≡ B₃₉ A₃₉ₗ1554 9 refl

--   叶 1555: 路径 (12, 9, 7, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1555 : Fin 3 → Fin 1
s₃₉ₗ1555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1556: 路径 (12, 9, 7, 4, 4, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1556 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1556 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1556 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1556 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1556 fzero fzero = refl
orth₃₉ₗ1556 fzero (fsuc fzero) = refl
orth₃₉ₗ1556 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1556 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1556 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1556 = line-bound≡ B₃₉ A₃₉ₗ1556 9 refl

--   叶 1557: 路径 (12, 9, 7, 4, 4, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1557 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1557 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1557 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1557 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1557 fzero fzero = refl
orth₃₉ₗ1557 fzero (fsuc fzero) = refl
orth₃₉ₗ1557 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1557 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1557 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1557 = line-bound≡ B₃₉ A₃₉ₗ1557 9 refl

--   叶 1558: 路径 (12, 9, 7, 4, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1558 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1558 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1558 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1558 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1558 fzero fzero = refl
orth₃₉ₗ1558 fzero (fsuc fzero) = refl
orth₃₉ₗ1558 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1558 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1558 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1558 = line-bound≡ B₃₉ A₃₉ₗ1558 9 refl

--   叶 1559: 路径 (12, 9, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1559 : Fin 3 → Fin 1
s₃₉ₗ1559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1560: 路径 (12, 9, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1560 : Fin 1 → Fin 1
s₃₉ₗ1560 = (λ { fzero → fzero })

--   叶 1561: 路径 (12, 9, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1561 : Fin 1 → Fin 1
s₃₉ₗ1561 = (λ { fzero → fzero })

--   叶 1562: 路径 (12, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1562 : Fin 2 → Fin 1
s₃₉ₗ1562 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1563: 路径 (12, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1563 : Fin 3 → Fin 1
s₃₉ₗ1563 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1564: 路径 (12, 9, 8, 1), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1564 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1564 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1564 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1564 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1564 fzero fzero = refl
orth₃₉ₗ1564 fzero (fsuc fzero) = refl
orth₃₉ₗ1564 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1564 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1564 = line-bound≡ B₃₉ A₃₉ₗ1564 9 refl

--   叶 1565: 路径 (12, 9, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1565 : Fin 3 → Fin 1
s₃₉ₗ1565 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1566: 路径 (12, 9, 8, 2, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1566 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1566 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1566 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1566 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1566 fzero fzero = refl
orth₃₉ₗ1566 fzero (fsuc fzero) = refl
orth₃₉ₗ1566 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1566 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1566 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1566 = line-bound≡ B₃₉ A₃₉ₗ1566 9 refl

--   叶 1567: 路径 (12, 9, 8, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1567 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1567 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1567 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1567 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1567 fzero fzero = refl
orth₃₉ₗ1567 fzero (fsuc fzero) = refl
orth₃₉ₗ1567 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1567 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1567 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1567 = line-bound≡ B₃₉ A₃₉ₗ1567 9 refl

--   叶 1568: 路径 (12, 9, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1568 : Fin 3 → Fin 1
s₃₉ₗ1568 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1569: 路径 (12, 9, 8, 3, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1569 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1569 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1569 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1569 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1569 fzero fzero = refl
orth₃₉ₗ1569 fzero (fsuc fzero) = refl
orth₃₉ₗ1569 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1569 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1569 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1569 = line-bound≡ B₃₉ A₃₉ₗ1569 9 refl

--   叶 1570: 路径 (12, 9, 8, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1570 : Fin 3 → Fin 1
s₃₉ₗ1570 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1571: 路径 (12, 9, 8, 3, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1571 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1571 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1571 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1571 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1571 fzero fzero = refl
orth₃₉ₗ1571 fzero (fsuc fzero) = refl
orth₃₉ₗ1571 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1571 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1571 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1571 = line-bound≡ B₃₉ A₃₉ₗ1571 9 refl

--   叶 1572: 路径 (12, 9, 8, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1572 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1572 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1572 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1572 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1572 fzero fzero = refl
orth₃₉ₗ1572 fzero (fsuc fzero) = refl
orth₃₉ₗ1572 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1572 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1572 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1572 = line-bound≡ B₃₉ A₃₉ₗ1572 9 refl

--   叶 1573: 路径 (12, 9, 8, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1573 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1573 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1573 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1573 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1573 fzero fzero = refl
orth₃₉ₗ1573 fzero (fsuc fzero) = refl
orth₃₉ₗ1573 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1573 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1573 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1573 = line-bound≡ B₃₉ A₃₉ₗ1573 9 refl

--   叶 1574: 路径 (12, 9, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1574 : Fin 3 → Fin 1
s₃₉ₗ1574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1575: 路径 (12, 9, 8, 4, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1575 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1575 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1575 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1575 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1575 fzero fzero = refl
orth₃₉ₗ1575 fzero (fsuc fzero) = refl
orth₃₉ₗ1575 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1575 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1575 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1575 = line-bound≡ B₃₉ A₃₉ₗ1575 9 refl

--   叶 1576: 路径 (12, 9, 8, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1576 : Fin 3 → Fin 1
s₃₉ₗ1576 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1577: 路径 (12, 9, 8, 4, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1577 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1577 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1577 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1577 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1577 fzero fzero = refl
orth₃₉ₗ1577 fzero (fsuc fzero) = refl
orth₃₉ₗ1577 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1577 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1577 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1577 = line-bound≡ B₃₉ A₃₉ₗ1577 9 refl

--   叶 1578: 路径 (12, 9, 8, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1578 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1578 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1578 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1578 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1578 fzero fzero = refl
orth₃₉ₗ1578 fzero (fsuc fzero) = refl
orth₃₉ₗ1578 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1578 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1578 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1578 = line-bound≡ B₃₉ A₃₉ₗ1578 9 refl

--   叶 1579: 路径 (12, 9, 8, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1579 : Fin 3 → Fin 1
s₃₉ₗ1579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1580: 路径 (12, 9, 8, 4, 3, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1580 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1580 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1580 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1580 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1580 fzero fzero = refl
orth₃₉ₗ1580 fzero (fsuc fzero) = refl
orth₃₉ₗ1580 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1580 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1580 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1580 = line-bound≡ B₃₉ A₃₉ₗ1580 9 refl

--   叶 1581: 路径 (12, 9, 8, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1581 : Fin 3 → Fin 1
s₃₉ₗ1581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1582: 路径 (12, 9, 8, 4, 3, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1582 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1582 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1582 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1582 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1582 fzero fzero = refl
orth₃₉ₗ1582 fzero (fsuc fzero) = refl
orth₃₉ₗ1582 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1582 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1582 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1582 = line-bound≡ B₃₉ A₃₉ₗ1582 9 refl

--   叶 1583: 路径 (12, 9, 8, 4, 3, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1583 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1583 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1583 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1583 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1583 fzero fzero = refl
orth₃₉ₗ1583 fzero (fsuc fzero) = refl
orth₃₉ₗ1583 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1583 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1583 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1583 = line-bound≡ B₃₉ A₃₉ₗ1583 9 refl

--   叶 1584: 路径 (12, 9, 8, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1584 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1584 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1584 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1584 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1584 fzero fzero = refl
orth₃₉ₗ1584 fzero (fsuc fzero) = refl
orth₃₉ₗ1584 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1584 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1584 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1584 = line-bound≡ B₃₉ A₃₉ₗ1584 9 refl

--   叶 1585: 路径 (12, 9, 8, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1585 : Fin 3 → Fin 1
s₃₉ₗ1585 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1586: 路径 (12, 9, 8, 4, 4, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1586 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1586 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1586 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1586 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1586 fzero fzero = refl
orth₃₉ₗ1586 fzero (fsuc fzero) = refl
orth₃₉ₗ1586 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1586 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1586 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1586 = line-bound≡ B₃₉ A₃₉ₗ1586 9 refl

--   叶 1587: 路径 (12, 9, 8, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1587 : Fin 3 → Fin 1
s₃₉ₗ1587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1588: 路径 (12, 9, 8, 4, 4, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1588 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1588 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1588 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1588 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1588 fzero fzero = refl
orth₃₉ₗ1588 fzero (fsuc fzero) = refl
orth₃₉ₗ1588 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1588 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1588 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1588 = line-bound≡ B₃₉ A₃₉ₗ1588 9 refl

--   叶 1589: 路径 (12, 9, 8, 4, 4, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1589 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1589 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1589 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1589 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1589 fzero fzero = refl
orth₃₉ₗ1589 fzero (fsuc fzero) = refl
orth₃₉ₗ1589 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1589 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1589 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1589 = line-bound≡ B₃₉ A₃₉ₗ1589 9 refl

--   叶 1590: 路径 (12, 9, 8, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1590 : Fin 3 → Fin 1
s₃₉ₗ1590 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1591: 路径 (12, 9, 8, 4, 4, 3, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1591 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1591 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1591 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1591 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1591 fzero fzero = refl
orth₃₉ₗ1591 fzero (fsuc fzero) = refl
orth₃₉ₗ1591 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1591 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1591 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1591 = line-bound≡ B₃₉ A₃₉ₗ1591 9 refl

--   叶 1592: 路径 (12, 9, 8, 4, 4, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1592 : Fin 3 → Fin 1
s₃₉ₗ1592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1593: 路径 (12, 9, 8, 4, 4, 3, 2, 1), 选格 [0, 1, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1593 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1593 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1593 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1593 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1593 fzero fzero = refl
orth₃₉ₗ1593 fzero (fsuc fzero) = refl
orth₃₉ₗ1593 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1593 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1593 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1593 = line-bound≡ B₃₉ A₃₉ₗ1593 9 refl

--   叶 1594: 路径 (12, 9, 8, 4, 4, 3, 2, 2), 选格 [1, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1594 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1594 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1594 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1594 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1594 fzero fzero = refl
orth₃₉ₗ1594 fzero (fsuc fzero) = refl
orth₃₉ₗ1594 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1594 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1594 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1594 = line-bound≡ B₃₉ A₃₉ₗ1594 9 refl

--   叶 1595: 路径 (12, 9, 8, 4, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1595 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1595 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1595 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1595 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1595 fzero fzero = refl
orth₃₉ₗ1595 fzero (fsuc fzero) = refl
orth₃₉ₗ1595 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1595 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1595 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1595 = line-bound≡ B₃₉ A₃₉ₗ1595 9 refl

--   叶 1596: 路径 (12, 9, 8, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1596 : Fin 3 → Fin 1
s₃₉ₗ1596 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1597: 路径 (12, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1597 : Fin 1 → Fin 1
s₃₉ₗ1597 = (λ { fzero → fzero })

--   叶 1598: 路径 (12, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1598 : Fin 1 → Fin 1
s₃₉ₗ1598 = (λ { fzero → fzero })

--   叶 1599: 路径 (12, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1599 : Fin 3 → Fin 1
s₃₉ₗ1599 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1600: 路径 (12, 9, 8, 7, 1), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1600 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1600 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1600 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1600 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1600 fzero fzero = refl
orth₃₉ₗ1600 fzero (fsuc fzero) = refl
orth₃₉ₗ1600 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1600 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1600 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1600 = line-bound≡ B₃₉ A₃₉ₗ1600 9 refl

--   叶 1601: 路径 (12, 9, 8, 7, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1601 : Fin 3 → Fin 1
s₃₉ₗ1601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1602: 路径 (12, 9, 8, 7, 2, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1602 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1602 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1602 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1602 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1602 fzero fzero = refl
orth₃₉ₗ1602 fzero (fsuc fzero) = refl
orth₃₉ₗ1602 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1602 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1602 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1602 = line-bound≡ B₃₉ A₃₉ₗ1602 9 refl

--   叶 1603: 路径 (12, 9, 8, 7, 2, 2), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1603 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1603 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1603 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1603 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1603 fzero fzero = refl
orth₃₉ₗ1603 fzero (fsuc fzero) = refl
orth₃₉ₗ1603 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1603 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1603 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1603 = line-bound≡ B₃₉ A₃₉ₗ1603 9 refl

--   叶 1604: 路径 (12, 9, 8, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1604 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1604 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1604 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1604 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1604 fzero fzero = refl
orth₃₉ₗ1604 fzero (fsuc fzero) = refl
orth₃₉ₗ1604 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1604 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1604 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1604 = line-bound≡ B₃₉ A₃₉ₗ1604 9 refl

--   叶 1605: 路径 (12, 9, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1605 : Fin 3 → Fin 1
s₃₉ₗ1605 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1606: 路径 (12, 9, 8, 7, 4, 1), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1606 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1606 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1606 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1606 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1606 fzero fzero = refl
orth₃₉ₗ1606 fzero (fsuc fzero) = refl
orth₃₉ₗ1606 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1606 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1606 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1606 = line-bound≡ B₃₉ A₃₉ₗ1606 9 refl

--   叶 1607: 路径 (12, 9, 8, 7, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1607 : Fin 3 → Fin 1
s₃₉ₗ1607 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1608: 路径 (12, 9, 8, 7, 4, 2, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1608 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1608 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1608 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1608 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1608 fzero fzero = refl
orth₃₉ₗ1608 fzero (fsuc fzero) = refl
orth₃₉ₗ1608 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1608 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1608 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1608 = line-bound≡ B₃₉ A₃₉ₗ1608 9 refl

--   叶 1609: 路径 (12, 9, 8, 7, 4, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1609 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1609 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1609 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1609 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1609 fzero fzero = refl
orth₃₉ₗ1609 fzero (fsuc fzero) = refl
orth₃₉ₗ1609 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1609 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1609 = line-bound≡ B₃₉ A₃₉ₗ1609 9 refl

--   叶 1610: 路径 (12, 9, 8, 7, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1610 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1610 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1610 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1610 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1610 fzero fzero = refl
orth₃₉ₗ1610 fzero (fsuc fzero) = refl
orth₃₉ₗ1610 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1610 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1610 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1610 = line-bound≡ B₃₉ A₃₉ₗ1610 9 refl

--   叶 1611: 路径 (12, 9, 8, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1611 : Fin 3 → Fin 1
s₃₉ₗ1611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1612: 路径 (12, 9, 8, 7, 4, 4, 1), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1612 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1612 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1612 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1612 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1612 fzero fzero = refl
orth₃₉ₗ1612 fzero (fsuc fzero) = refl
orth₃₉ₗ1612 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1612 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1612 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1612 = line-bound≡ B₃₉ A₃₉ₗ1612 9 refl

--   叶 1613: 路径 (12, 9, 8, 7, 4, 4, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1613 : Fin 3 → Fin 1
s₃₉ₗ1613 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1614: 路径 (12, 9, 8, 7, 4, 4, 2, 1), 选格 [0, 1, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1614 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1614 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1614 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1614 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1614 fzero fzero = refl
orth₃₉ₗ1614 fzero (fsuc fzero) = refl
orth₃₉ₗ1614 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1614 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1614 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1614 = line-bound≡ B₃₉ A₃₉ₗ1614 9 refl

--   叶 1615: 路径 (12, 9, 8, 7, 4, 4, 2, 2), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1615 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1615 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1615 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1615 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1615 fzero fzero = refl
orth₃₉ₗ1615 fzero (fsuc fzero) = refl
orth₃₉ₗ1615 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1615 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1615 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1615 = line-bound≡ B₃₉ A₃₉ₗ1615 9 refl

--   叶 1616: 路径 (12, 9, 8, 7, 4, 4, 3), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1616 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1616 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1616 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1616 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1616 fzero fzero = refl
orth₃₉ₗ1616 fzero (fsuc fzero) = refl
orth₃₉ₗ1616 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1616 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1616 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1616 = line-bound≡ B₃₉ A₃₉ₗ1616 9 refl

--   叶 1617: 路径 (12, 9, 8, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1617 : Fin 3 → Fin 1
s₃₉ₗ1617 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1618: 路径 (12, 9, 8, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1618 : Fin 1 → Fin 1
s₃₉ₗ1618 = (λ { fzero → fzero })

--   叶 1619: 路径 (12, 9, 8, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1619 : Fin 1 → Fin 1
s₃₉ₗ1619 = (λ { fzero → fzero })

--   叶 1620: 路径 (12, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1620 : Fin 2 → Fin 1
s₃₉ₗ1620 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1621: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1621 : Fin 2 → Fin 1
s₃₉ₗ1621 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1622: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1622 : Fin 2 → Fin 1
s₃₉ₗ1622 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1623: 路径 (12, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1623 : Fin 3 → Fin 1
s₃₉ₗ1623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1624: 路径 (12, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1624 : Fin 3 → Fin 1
s₃₉ₗ1624 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1625: 路径 (12, 10, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1625 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1625 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1625 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1625 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1625 fzero fzero = refl
orth₃₉ₗ1625 fzero (fsuc fzero) = refl
orth₃₉ₗ1625 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1625 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1625 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1625 = line-bound≡ B₃₉ A₃₉ₗ1625 9 refl

--   叶 1626: 路径 (12, 10, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1626 : Fin 3 → Fin 1
s₃₉ₗ1626 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1627: 路径 (12, 10, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1627 : Fin 3 → Fin 1
s₃₉ₗ1627 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1628: 路径 (12, 10, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1628 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1628 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1628 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1628 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1628 fzero fzero = refl
orth₃₉ₗ1628 fzero (fsuc fzero) = refl
orth₃₉ₗ1628 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1628 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1628 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1628 = line-bound≡ B₃₉ A₃₉ₗ1628 9 refl

--   叶 1629: 路径 (12, 10, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1629 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1629 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1629 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1629 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1629 fzero fzero = refl
orth₃₉ₗ1629 fzero (fsuc fzero) = refl
orth₃₉ₗ1629 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1629 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1629 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1629 = line-bound≡ B₃₉ A₃₉ₗ1629 9 refl

--   叶 1630: 路径 (12, 10, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1630 : Fin 3 → Fin 1
s₃₉ₗ1630 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1631: 路径 (12, 10, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1631 : Fin 3 → Fin 1
s₃₉ₗ1631 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1632: 路径 (12, 10, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1632 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1632 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1632 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1632 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1632 fzero fzero = refl
orth₃₉ₗ1632 fzero (fsuc fzero) = refl
orth₃₉ₗ1632 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1632 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1632 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1632 = line-bound≡ B₃₉ A₃₉ₗ1632 9 refl

--   叶 1633: 路径 (12, 10, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1633 : Fin 3 → Fin 1
s₃₉ₗ1633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1634: 路径 (12, 10, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1634 : Fin 3 → Fin 1
s₃₉ₗ1634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1635: 路径 (12, 10, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1635 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1635 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1635 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1635 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1635 fzero fzero = refl
orth₃₉ₗ1635 fzero (fsuc fzero) = refl
orth₃₉ₗ1635 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1635 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1635 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1635 = line-bound≡ B₃₉ A₃₉ₗ1635 9 refl

--   叶 1636: 路径 (12, 10, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1636 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1636 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1636 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1636 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1636 fzero fzero = refl
orth₃₉ₗ1636 fzero (fsuc fzero) = refl
orth₃₉ₗ1636 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1636 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1636 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1636 = line-bound≡ B₃₉ A₃₉ₗ1636 9 refl

--   叶 1637: 路径 (12, 10, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1637 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1637 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1637 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1637 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1637 fzero fzero = refl
orth₃₉ₗ1637 fzero (fsuc fzero) = refl
orth₃₉ₗ1637 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1637 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1637 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1637 = line-bound≡ B₃₉ A₃₉ₗ1637 9 refl

--   叶 1638: 路径 (12, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1638 : Fin 3 → Fin 1
s₃₉ₗ1638 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1639: 路径 (12, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1639 : Fin 3 → Fin 1
s₃₉ₗ1639 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1640: 路径 (12, 10, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1640 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1640 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1640 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1640 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1640 fzero fzero = refl
orth₃₉ₗ1640 fzero (fsuc fzero) = refl
orth₃₉ₗ1640 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1640 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1640 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1640 = line-bound≡ B₃₉ A₃₉ₗ1640 9 refl

--   叶 1641: 路径 (12, 10, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1641 : Fin 3 → Fin 1
s₃₉ₗ1641 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1642: 路径 (12, 10, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1642 : Fin 3 → Fin 1
s₃₉ₗ1642 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1643: 路径 (12, 10, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1643 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1643 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1643 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1643 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1643 fzero fzero = refl
orth₃₉ₗ1643 fzero (fsuc fzero) = refl
orth₃₉ₗ1643 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1643 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1643 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1643 = line-bound≡ B₃₉ A₃₉ₗ1643 9 refl

--   叶 1644: 路径 (12, 10, 4, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1644 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1644 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1644 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1644 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1644 fzero fzero = refl
orth₃₉ₗ1644 fzero (fsuc fzero) = refl
orth₃₉ₗ1644 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1644 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1644 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1644 = line-bound≡ B₃₉ A₃₉ₗ1644 9 refl

--   叶 1645: 路径 (12, 10, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1645 : Fin 3 → Fin 1
s₃₉ₗ1645 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1646: 路径 (12, 10, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1646 : Fin 3 → Fin 1
s₃₉ₗ1646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1647: 路径 (12, 10, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1647 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1647 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1647 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1647 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1647 fzero fzero = refl
orth₃₉ₗ1647 fzero (fsuc fzero) = refl
orth₃₉ₗ1647 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1647 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1647 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1647 = line-bound≡ B₃₉ A₃₉ₗ1647 9 refl

--   叶 1648: 路径 (12, 10, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1648 : Fin 3 → Fin 1
s₃₉ₗ1648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1649: 路径 (12, 10, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1649 : Fin 3 → Fin 1
s₃₉ₗ1649 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1650: 路径 (12, 10, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1650 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1650 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1650 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1650 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1650 fzero fzero = refl
orth₃₉ₗ1650 fzero (fsuc fzero) = refl
orth₃₉ₗ1650 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1650 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1650 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1650 = line-bound≡ B₃₉ A₃₉ₗ1650 9 refl

--   叶 1651: 路径 (12, 10, 4, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1651 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1651 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1651 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1651 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1651 fzero fzero = refl
orth₃₉ₗ1651 fzero (fsuc fzero) = refl
orth₃₉ₗ1651 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1651 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1651 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1651 = line-bound≡ B₃₉ A₃₉ₗ1651 9 refl

--   叶 1652: 路径 (12, 10, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1652 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1652 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1652 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1652 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1652 fzero fzero = refl
orth₃₉ₗ1652 fzero (fsuc fzero) = refl
orth₃₉ₗ1652 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1652 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1652 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1652 = line-bound≡ B₃₉ A₃₉ₗ1652 9 refl

--   叶 1653: 路径 (12, 10, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1653 : Fin 3 → Fin 1
s₃₉ₗ1653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1654: 路径 (12, 10, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1654 : Fin 3 → Fin 1
s₃₉ₗ1654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1655: 路径 (12, 10, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1655 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1655 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1655 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1655 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1655 fzero fzero = refl
orth₃₉ₗ1655 fzero (fsuc fzero) = refl
orth₃₉ₗ1655 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1655 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1655 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1655 = line-bound≡ B₃₉ A₃₉ₗ1655 9 refl

--   叶 1656: 路径 (12, 10, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1656 : Fin 3 → Fin 1
s₃₉ₗ1656 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1657: 路径 (12, 10, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1657 : Fin 3 → Fin 1
s₃₉ₗ1657 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1658: 路径 (12, 10, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1658 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1658 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1658 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1658 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1658 fzero fzero = refl
orth₃₉ₗ1658 fzero (fsuc fzero) = refl
orth₃₉ₗ1658 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1658 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1658 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1658 = line-bound≡ B₃₉ A₃₉ₗ1658 9 refl

--   叶 1659: 路径 (12, 10, 4, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1659 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1659 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1659 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1659 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1659 fzero fzero = refl
orth₃₉ₗ1659 fzero (fsuc fzero) = refl
orth₃₉ₗ1659 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1659 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1659 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1659 = line-bound≡ B₃₉ A₃₉ₗ1659 9 refl

--   叶 1660: 路径 (12, 10, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1660 : Fin 3 → Fin 1
s₃₉ₗ1660 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1661: 路径 (12, 10, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1661 : Fin 3 → Fin 1
s₃₉ₗ1661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1662: 路径 (12, 10, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1662 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1662 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1662 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1662 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1662 fzero fzero = refl
orth₃₉ₗ1662 fzero (fsuc fzero) = refl
orth₃₉ₗ1662 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1662 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1662 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1662 = line-bound≡ B₃₉ A₃₉ₗ1662 9 refl

--   叶 1663: 路径 (12, 10, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1663 : Fin 3 → Fin 1
s₃₉ₗ1663 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1664: 路径 (12, 10, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1664 : Fin 3 → Fin 1
s₃₉ₗ1664 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1665: 路径 (12, 10, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1665 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1665 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1665 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1665 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1665 fzero fzero = refl
orth₃₉ₗ1665 fzero (fsuc fzero) = refl
orth₃₉ₗ1665 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1665 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1665 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1665 = line-bound≡ B₃₉ A₃₉ₗ1665 9 refl

--   叶 1666: 路径 (12, 10, 4, 4, 3, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1666 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1666 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1666 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1666 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1666 fzero fzero = refl
orth₃₉ₗ1666 fzero (fsuc fzero) = refl
orth₃₉ₗ1666 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1666 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1666 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1666 = line-bound≡ B₃₉ A₃₉ₗ1666 9 refl

--   叶 1667: 路径 (12, 10, 4, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1667 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1667 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1667 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1667 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1667 fzero fzero = refl
orth₃₉ₗ1667 fzero (fsuc fzero) = refl
orth₃₉ₗ1667 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1667 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1667 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1667 = line-bound≡ B₃₉ A₃₉ₗ1667 9 refl

--   叶 1668: 路径 (12, 10, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1668 : Fin 3 → Fin 1
s₃₉ₗ1668 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1669: 路径 (12, 10, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1669 : Fin 1 → Fin 1
s₃₉ₗ1669 = (λ { fzero → fzero })

--   叶 1670: 路径 (12, 10, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1670 : Fin 1 → Fin 1
s₃₉ₗ1670 = (λ { fzero → fzero })

--   叶 1671: 路径 (12, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1671 : Fin 3 → Fin 1
s₃₉ₗ1671 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1672: 路径 (12, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1672 : Fin 3 → Fin 1
s₃₉ₗ1672 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1673: 路径 (12, 10, 7, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1673 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1673 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1673 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1673 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1673 fzero fzero = refl
orth₃₉ₗ1673 fzero (fsuc fzero) = refl
orth₃₉ₗ1673 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1673 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1673 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1673 = line-bound≡ B₃₉ A₃₉ₗ1673 9 refl

--   叶 1674: 路径 (12, 10, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1674 : Fin 3 → Fin 1
s₃₉ₗ1674 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1675: 路径 (12, 10, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1675 : Fin 3 → Fin 1
s₃₉ₗ1675 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1676: 路径 (12, 10, 7, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1676 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1676 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1676 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1676 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1676 fzero fzero = refl
orth₃₉ₗ1676 fzero (fsuc fzero) = refl
orth₃₉ₗ1676 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1676 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1676 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1676 = line-bound≡ B₃₉ A₃₉ₗ1676 9 refl

--   叶 1677: 路径 (12, 10, 7, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1677 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1677 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1677 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1677 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1677 fzero fzero = refl
orth₃₉ₗ1677 fzero (fsuc fzero) = refl
orth₃₉ₗ1677 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1677 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1677 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1677 = line-bound≡ B₃₉ A₃₉ₗ1677 9 refl

--   叶 1678: 路径 (12, 10, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1678 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1678 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1678 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1678 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1678 fzero fzero = refl
orth₃₉ₗ1678 fzero (fsuc fzero) = refl
orth₃₉ₗ1678 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1678 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1678 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1678 = line-bound≡ B₃₉ A₃₉ₗ1678 9 refl

--   叶 1679: 路径 (12, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1679 : Fin 3 → Fin 1
s₃₉ₗ1679 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1680: 路径 (12, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1680 : Fin 3 → Fin 1
s₃₉ₗ1680 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1681: 路径 (12, 10, 7, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1681 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1681 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1681 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1681 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1681 fzero fzero = refl
orth₃₉ₗ1681 fzero (fsuc fzero) = refl
orth₃₉ₗ1681 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1681 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1681 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1681 = line-bound≡ B₃₉ A₃₉ₗ1681 9 refl

--   叶 1682: 路径 (12, 10, 7, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1682 : Fin 3 → Fin 1
s₃₉ₗ1682 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1683: 路径 (12, 10, 7, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1683 : Fin 3 → Fin 1
s₃₉ₗ1683 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1684: 路径 (12, 10, 7, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1684 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1684 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1684 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1684 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1684 fzero fzero = refl
orth₃₉ₗ1684 fzero (fsuc fzero) = refl
orth₃₉ₗ1684 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1684 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1684 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1684 = line-bound≡ B₃₉ A₃₉ₗ1684 9 refl

--   叶 1685: 路径 (12, 10, 7, 4, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1685 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1685 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1685 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1685 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1685 fzero fzero = refl
orth₃₉ₗ1685 fzero (fsuc fzero) = refl
orth₃₉ₗ1685 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1685 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1685 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1685 = line-bound≡ B₃₉ A₃₉ₗ1685 9 refl

--   叶 1686: 路径 (12, 10, 7, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1686 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1686 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1686 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1686 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1686 fzero fzero = refl
orth₃₉ₗ1686 fzero (fsuc fzero) = refl
orth₃₉ₗ1686 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1686 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1686 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1686 = line-bound≡ B₃₉ A₃₉ₗ1686 9 refl

--   叶 1687: 路径 (12, 10, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1687 : Fin 3 → Fin 1
s₃₉ₗ1687 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1688: 路径 (12, 10, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1688 : Fin 3 → Fin 1
s₃₉ₗ1688 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1689: 路径 (12, 10, 7, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1689 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1689 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1689 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1689 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1689 fzero fzero = refl
orth₃₉ₗ1689 fzero (fsuc fzero) = refl
orth₃₉ₗ1689 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1689 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1689 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1689 = line-bound≡ B₃₉ A₃₉ₗ1689 9 refl

--   叶 1690: 路径 (12, 10, 7, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1690 : Fin 3 → Fin 1
s₃₉ₗ1690 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1691: 路径 (12, 10, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1691 : Fin 3 → Fin 1
s₃₉ₗ1691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1692: 路径 (12, 10, 7, 4, 4, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1692 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1692 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1692 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1692 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1692 fzero fzero = refl
orth₃₉ₗ1692 fzero (fsuc fzero) = refl
orth₃₉ₗ1692 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1692 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1692 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1692 = line-bound≡ B₃₉ A₃₉ₗ1692 9 refl

--   叶 1693: 路径 (12, 10, 7, 4, 4, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1693 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1693 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1693 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1693 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1693 fzero fzero = refl
orth₃₉ₗ1693 fzero (fsuc fzero) = refl
orth₃₉ₗ1693 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1693 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1693 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1693 = line-bound≡ B₃₉ A₃₉ₗ1693 9 refl

--   叶 1694: 路径 (12, 10, 7, 4, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1694 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1694 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1694 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1694 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1694 fzero fzero = refl
orth₃₉ₗ1694 fzero (fsuc fzero) = refl
orth₃₉ₗ1694 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1694 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1694 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1694 = line-bound≡ B₃₉ A₃₉ₗ1694 9 refl

--   叶 1695: 路径 (12, 10, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1695 : Fin 3 → Fin 1
s₃₉ₗ1695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1696: 路径 (12, 10, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1696 : Fin 1 → Fin 1
s₃₉ₗ1696 = (λ { fzero → fzero })

--   叶 1697: 路径 (12, 10, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1697 : Fin 1 → Fin 1
s₃₉ₗ1697 = (λ { fzero → fzero })

--   叶 1698: 路径 (12, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1698 : Fin 2 → Fin 1
s₃₉ₗ1698 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1699: 路径 (12, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1699 : Fin 3 → Fin 1
s₃₉ₗ1699 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1700: 路径 (12, 10, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1700 : Fin 3 → Fin 1
s₃₉ₗ1700 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1701: 路径 (12, 10, 8, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1701 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1701 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1701 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1701 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1701 fzero fzero = refl
orth₃₉ₗ1701 fzero (fsuc fzero) = refl
orth₃₉ₗ1701 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1701 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1701 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1701 = line-bound≡ B₃₉ A₃₉ₗ1701 9 refl

--   叶 1702: 路径 (12, 10, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1702 : Fin 3 → Fin 1
s₃₉ₗ1702 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1703: 路径 (12, 10, 8, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1703 : Fin 3 → Fin 1
s₃₉ₗ1703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1704: 路径 (12, 10, 8, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1704 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1704 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1704 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1704 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1704 fzero fzero = refl
orth₃₉ₗ1704 fzero (fsuc fzero) = refl
orth₃₉ₗ1704 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1704 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1704 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1704 = line-bound≡ B₃₉ A₃₉ₗ1704 9 refl

--   叶 1705: 路径 (12, 10, 8, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1705 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1705 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1705 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1705 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1705 fzero fzero = refl
orth₃₉ₗ1705 fzero (fsuc fzero) = refl
orth₃₉ₗ1705 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1705 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1705 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1705 = line-bound≡ B₃₉ A₃₉ₗ1705 9 refl

--   叶 1706: 路径 (12, 10, 8, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1706 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1706 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1706 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1706 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1706 fzero fzero = refl
orth₃₉ₗ1706 fzero (fsuc fzero) = refl
orth₃₉ₗ1706 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1706 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1706 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1706 = line-bound≡ B₃₉ A₃₉ₗ1706 9 refl

--   叶 1707: 路径 (12, 10, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1707 : Fin 3 → Fin 1
s₃₉ₗ1707 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1708: 路径 (12, 10, 8, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1708 : Fin 3 → Fin 1
s₃₉ₗ1708 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1709: 路径 (12, 10, 8, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1709 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1709 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1709 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1709 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1709 fzero fzero = refl
orth₃₉ₗ1709 fzero (fsuc fzero) = refl
orth₃₉ₗ1709 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1709 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1709 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1709 = line-bound≡ B₃₉ A₃₉ₗ1709 9 refl

--   叶 1710: 路径 (12, 10, 8, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1710 : Fin 3 → Fin 1
s₃₉ₗ1710 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1711: 路径 (12, 10, 8, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1711 : Fin 3 → Fin 1
s₃₉ₗ1711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1712: 路径 (12, 10, 8, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1712 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1712 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1712 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1712 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1712 fzero fzero = refl
orth₃₉ₗ1712 fzero (fsuc fzero) = refl
orth₃₉ₗ1712 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1712 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1712 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1712 = line-bound≡ B₃₉ A₃₉ₗ1712 9 refl

--   叶 1713: 路径 (12, 10, 8, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1713 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1713 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1713 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1713 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1713 fzero fzero = refl
orth₃₉ₗ1713 fzero (fsuc fzero) = refl
orth₃₉ₗ1713 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1713 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1713 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1713 = line-bound≡ B₃₉ A₃₉ₗ1713 9 refl

--   叶 1714: 路径 (12, 10, 8, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1714 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1714 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1714 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1714 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1714 fzero fzero = refl
orth₃₉ₗ1714 fzero (fsuc fzero) = refl
orth₃₉ₗ1714 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1714 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1714 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1714 = line-bound≡ B₃₉ A₃₉ₗ1714 9 refl

--   叶 1715: 路径 (12, 10, 8, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1715 : Fin 3 → Fin 1
s₃₉ₗ1715 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1716: 路径 (12, 10, 8, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1716 : Fin 3 → Fin 1
s₃₉ₗ1716 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1717: 路径 (12, 10, 8, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1717 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1717 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1717 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1717 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1717 fzero fzero = refl
orth₃₉ₗ1717 fzero (fsuc fzero) = refl
orth₃₉ₗ1717 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1717 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1717 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1717 = line-bound≡ B₃₉ A₃₉ₗ1717 9 refl

--   叶 1718: 路径 (12, 10, 8, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1718 : Fin 3 → Fin 1
s₃₉ₗ1718 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1719: 路径 (12, 10, 8, 4, 4, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1719 : Fin 3 → Fin 1
s₃₉ₗ1719 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1720: 路径 (12, 10, 8, 4, 4, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1720 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1720 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1720 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1720 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1720 fzero fzero = refl
orth₃₉ₗ1720 fzero (fsuc fzero) = refl
orth₃₉ₗ1720 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1720 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1720 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1720 = line-bound≡ B₃₉ A₃₉ₗ1720 9 refl

--   叶 1721: 路径 (12, 10, 8, 4, 4, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1721 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1721 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1721 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1721 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1721 fzero fzero = refl
orth₃₉ₗ1721 fzero (fsuc fzero) = refl
orth₃₉ₗ1721 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1721 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1721 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1721 = line-bound≡ B₃₉ A₃₉ₗ1721 9 refl

--   叶 1722: 路径 (12, 10, 8, 4, 4, 3), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1722 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1722 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1722 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1722 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1722 fzero fzero = refl
orth₃₉ₗ1722 fzero (fsuc fzero) = refl
orth₃₉ₗ1722 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1722 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1722 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1722 = line-bound≡ B₃₉ A₃₉ₗ1722 9 refl

--   叶 1723: 路径 (12, 10, 8, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1723 : Fin 3 → Fin 1
s₃₉ₗ1723 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1724: 路径 (12, 10, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1724 : Fin 1 → Fin 1
s₃₉ₗ1724 = (λ { fzero → fzero })

--   叶 1725: 路径 (12, 10, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1725 : Fin 1 → Fin 1
s₃₉ₗ1725 = (λ { fzero → fzero })

--   叶 1726: 路径 (12, 10, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1726 : Fin 3 → Fin 1
s₃₉ₗ1726 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1727: 路径 (12, 10, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1727 : Fin 3 → Fin 1
s₃₉ₗ1727 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1728: 路径 (12, 10, 8, 7, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1728 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1728 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1728 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1728 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1728 fzero fzero = refl
orth₃₉ₗ1728 fzero (fsuc fzero) = refl
orth₃₉ₗ1728 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1728 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1728 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1728 = line-bound≡ B₃₉ A₃₉ₗ1728 9 refl

--   叶 1729: 路径 (12, 10, 8, 7, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1729 : Fin 3 → Fin 1
s₃₉ₗ1729 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1730: 路径 (12, 10, 8, 7, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1730 : Fin 3 → Fin 1
s₃₉ₗ1730 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1731: 路径 (12, 10, 8, 7, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1731 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1731 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1731 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1731 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1731 fzero fzero = refl
orth₃₉ₗ1731 fzero (fsuc fzero) = refl
orth₃₉ₗ1731 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1731 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1731 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1731 = line-bound≡ B₃₉ A₃₉ₗ1731 9 refl

--   叶 1732: 路径 (12, 10, 8, 7, 2, 2), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1732 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1732 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1732 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1732 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1732 fzero fzero = refl
orth₃₉ₗ1732 fzero (fsuc fzero) = refl
orth₃₉ₗ1732 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1732 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1732 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1732 = line-bound≡ B₃₉ A₃₉ₗ1732 9 refl

--   叶 1733: 路径 (12, 10, 8, 7, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1733 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1733 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1733 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1733 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1733 fzero fzero = refl
orth₃₉ₗ1733 fzero (fsuc fzero) = refl
orth₃₉ₗ1733 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1733 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1733 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1733 = line-bound≡ B₃₉ A₃₉ₗ1733 9 refl

--   叶 1734: 路径 (12, 10, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1734 : Fin 3 → Fin 1
s₃₉ₗ1734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1735: 路径 (12, 10, 8, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1735 : Fin 3 → Fin 1
s₃₉ₗ1735 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1736: 路径 (12, 10, 8, 7, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1736 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1736 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1736 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1736 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1736 fzero fzero = refl
orth₃₉ₗ1736 fzero (fsuc fzero) = refl
orth₃₉ₗ1736 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1736 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1736 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1736 = line-bound≡ B₃₉ A₃₉ₗ1736 9 refl

--   叶 1737: 路径 (12, 10, 8, 7, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1737 : Fin 3 → Fin 1
s₃₉ₗ1737 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1738: 路径 (12, 10, 8, 7, 4, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1738 : Fin 3 → Fin 1
s₃₉ₗ1738 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1739: 路径 (12, 10, 8, 7, 4, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1739 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1739 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1739 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1739 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1739 fzero fzero = refl
orth₃₉ₗ1739 fzero (fsuc fzero) = refl
orth₃₉ₗ1739 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1739 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1739 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1739 = line-bound≡ B₃₉ A₃₉ₗ1739 9 refl

--   叶 1740: 路径 (12, 10, 8, 7, 4, 2, 2), 选格 [3, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1740 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1740 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1740 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1740 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1740 fzero fzero = refl
orth₃₉ₗ1740 fzero (fsuc fzero) = refl
orth₃₉ₗ1740 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1740 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1740 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1740 = line-bound≡ B₃₉ A₃₉ₗ1740 9 refl

--   叶 1741: 路径 (12, 10, 8, 7, 4, 3), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1741 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1741 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1741 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1741 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1741 fzero fzero = refl
orth₃₉ₗ1741 fzero (fsuc fzero) = refl
orth₃₉ₗ1741 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1741 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1741 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1741 = line-bound≡ B₃₉ A₃₉ₗ1741 9 refl

--   叶 1742: 路径 (12, 10, 8, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1742 : Fin 3 → Fin 1
s₃₉ₗ1742 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1743: 路径 (12, 10, 8, 7, 4, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1743 : Fin 3 → Fin 1
s₃₉ₗ1743 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1744: 路径 (12, 10, 8, 7, 4, 4, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1744 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1744 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1744 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1744 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1744 fzero fzero = refl
orth₃₉ₗ1744 fzero (fsuc fzero) = refl
orth₃₉ₗ1744 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1744 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1744 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1744 = line-bound≡ B₃₉ A₃₉ₗ1744 9 refl

--   叶 1745: 路径 (12, 10, 8, 7, 4, 4, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1745 : Fin 3 → Fin 1
s₃₉ₗ1745 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1746: 路径 (12, 10, 8, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1746 : Fin 3 → Fin 1
s₃₉ₗ1746 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1747: 路径 (12, 10, 8, 7, 4, 4, 2, 1, 1), 选格 [0, 7, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1747 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1747 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1747 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1747 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1747 fzero fzero = refl
orth₃₉ₗ1747 fzero (fsuc fzero) = refl
orth₃₉ₗ1747 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1747 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1747 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1747 = line-bound≡ B₃₉ A₃₉ₗ1747 9 refl

--   叶 1748: 路径 (12, 10, 8, 7, 4, 4, 2, 2), 选格 [3, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1748 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1748 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1748 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1748 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1748 fzero fzero = refl
orth₃₉ₗ1748 fzero (fsuc fzero) = refl
orth₃₉ₗ1748 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1748 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1748 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1748 = line-bound≡ B₃₉ A₃₉ₗ1748 9 refl

--   叶 1749: 路径 (12, 10, 8, 7, 4, 4, 3), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1749 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1749 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1749 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1749 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1749 fzero fzero = refl
orth₃₉ₗ1749 fzero (fsuc fzero) = refl
orth₃₉ₗ1749 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1749 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1749 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1749 = line-bound≡ B₃₉ A₃₉ₗ1749 9 refl

--   叶 1750: 路径 (12, 10, 8, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1750 : Fin 3 → Fin 1
s₃₉ₗ1750 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1751: 路径 (12, 10, 8, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1751 : Fin 1 → Fin 1
s₃₉ₗ1751 = (λ { fzero → fzero })

--   叶 1752: 路径 (12, 10, 8, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1752 : Fin 1 → Fin 1
s₃₉ₗ1752 = (λ { fzero → fzero })

--   叶 1753: 路径 (12, 10, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1753 : Fin 2 → Fin 1
s₃₉ₗ1753 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1754: 路径 (12, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1754 : Fin 2 → Fin 1
s₃₉ₗ1754 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1755: 路径 (12, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1755 : Fin 3 → Fin 1
s₃₉ₗ1755 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1756: 路径 (12, 10, 9, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1756 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1756 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1756 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1756 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1756 fzero fzero = refl
orth₃₉ₗ1756 fzero (fsuc fzero) = refl
orth₃₉ₗ1756 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1756 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1756 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1756 = line-bound≡ B₃₉ A₃₉ₗ1756 9 refl

--   叶 1757: 路径 (12, 10, 9, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1757 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1757 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1757 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1757 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1757 fzero fzero = refl
orth₃₉ₗ1757 fzero (fsuc fzero) = refl
orth₃₉ₗ1757 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1757 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1757 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1757 = line-bound≡ B₃₉ A₃₉ₗ1757 9 refl

--   叶 1758: 路径 (12, 10, 9, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1758 : Fin 3 → Fin 1
s₃₉ₗ1758 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1759: 路径 (12, 10, 9, 3, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1759 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1759 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1759 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1759 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1759 fzero fzero = refl
orth₃₉ₗ1759 fzero (fsuc fzero) = refl
orth₃₉ₗ1759 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1759 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1759 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1759 = line-bound≡ B₃₉ A₃₉ₗ1759 9 refl

--   叶 1760: 路径 (12, 10, 9, 3, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1760 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1760 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1760 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1760 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1760 fzero fzero = refl
orth₃₉ₗ1760 fzero (fsuc fzero) = refl
orth₃₉ₗ1760 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1760 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1760 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1760 = line-bound≡ B₃₉ A₃₉ₗ1760 9 refl

--   叶 1761: 路径 (12, 10, 9, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1761 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1761 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1761 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1761 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1761 fzero fzero = refl
orth₃₉ₗ1761 fzero (fsuc fzero) = refl
orth₃₉ₗ1761 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1761 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1761 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1761 = line-bound≡ B₃₉ A₃₉ₗ1761 9 refl

--   叶 1762: 路径 (12, 10, 9, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1762 : Fin 3 → Fin 1
s₃₉ₗ1762 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1763: 路径 (12, 10, 9, 4, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1763 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1763 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1763 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1763 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1763 fzero fzero = refl
orth₃₉ₗ1763 fzero (fsuc fzero) = refl
orth₃₉ₗ1763 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1763 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1763 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1763 = line-bound≡ B₃₉ A₃₉ₗ1763 9 refl

--   叶 1764: 路径 (12, 10, 9, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1764 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1764 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1764 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1764 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1764 fzero fzero = refl
orth₃₉ₗ1764 fzero (fsuc fzero) = refl
orth₃₉ₗ1764 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1764 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1764 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1764 = line-bound≡ B₃₉ A₃₉ₗ1764 9 refl

--   叶 1765: 路径 (12, 10, 9, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1765 : Fin 3 → Fin 1
s₃₉ₗ1765 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1766: 路径 (12, 10, 9, 4, 3, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1766 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1766 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1766 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1766 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1766 fzero fzero = refl
orth₃₉ₗ1766 fzero (fsuc fzero) = refl
orth₃₉ₗ1766 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1766 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1766 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1766 = line-bound≡ B₃₉ A₃₉ₗ1766 9 refl

--   叶 1767: 路径 (12, 10, 9, 4, 3, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1767 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1767 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1767 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1767 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1767 fzero fzero = refl
orth₃₉ₗ1767 fzero (fsuc fzero) = refl
orth₃₉ₗ1767 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1767 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1767 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1767 = line-bound≡ B₃₉ A₃₉ₗ1767 9 refl

--   叶 1768: 路径 (12, 10, 9, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1768 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1768 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1768 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1768 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1768 fzero fzero = refl
orth₃₉ₗ1768 fzero (fsuc fzero) = refl
orth₃₉ₗ1768 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1768 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1768 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1768 = line-bound≡ B₃₉ A₃₉ₗ1768 9 refl

--   叶 1769: 路径 (12, 10, 9, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1769 : Fin 3 → Fin 1
s₃₉ₗ1769 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1770: 路径 (12, 10, 9, 4, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1770 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1770 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1770 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1770 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1770 fzero fzero = refl
orth₃₉ₗ1770 fzero (fsuc fzero) = refl
orth₃₉ₗ1770 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1770 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1770 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1770 = line-bound≡ B₃₉ A₃₉ₗ1770 9 refl

--   叶 1771: 路径 (12, 10, 9, 4, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1771 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1771 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1771 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1771 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1771 fzero fzero = refl
orth₃₉ₗ1771 fzero (fsuc fzero) = refl
orth₃₉ₗ1771 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1771 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1771 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1771 = line-bound≡ B₃₉ A₃₉ₗ1771 9 refl

--   叶 1772: 路径 (12, 10, 9, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1772 : Fin 3 → Fin 1
s₃₉ₗ1772 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1773: 路径 (12, 10, 9, 4, 4, 3, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1773 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1773 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1773 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1773 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1773 fzero fzero = refl
orth₃₉ₗ1773 fzero (fsuc fzero) = refl
orth₃₉ₗ1773 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1773 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1773 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1773 = line-bound≡ B₃₉ A₃₉ₗ1773 9 refl

--   叶 1774: 路径 (12, 10, 9, 4, 4, 3, 2), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1774 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1774 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1774 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1774 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1774 fzero fzero = refl
orth₃₉ₗ1774 fzero (fsuc fzero) = refl
orth₃₉ₗ1774 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1774 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1774 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1774 = line-bound≡ B₃₉ A₃₉ₗ1774 9 refl

--   叶 1775: 路径 (12, 10, 9, 4, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1775 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1775 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1775 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1775 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1775 fzero fzero = refl
orth₃₉ₗ1775 fzero (fsuc fzero) = refl
orth₃₉ₗ1775 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1775 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1775 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1775 = line-bound≡ B₃₉ A₃₉ₗ1775 9 refl

--   叶 1776: 路径 (12, 10, 9, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1776 : Fin 3 → Fin 1
s₃₉ₗ1776 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1777: 路径 (12, 10, 9, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1777 : Fin 1 → Fin 1
s₃₉ₗ1777 = (λ { fzero → fzero })

--   叶 1778: 路径 (12, 10, 9, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1778 : Fin 1 → Fin 1
s₃₉ₗ1778 = (λ { fzero → fzero })

--   叶 1779: 路径 (12, 10, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1779 : Fin 3 → Fin 1
s₃₉ₗ1779 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1780: 路径 (12, 10, 9, 7, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1780 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1780 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1780 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1780 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1780 fzero fzero = refl
orth₃₉ₗ1780 fzero (fsuc fzero) = refl
orth₃₉ₗ1780 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1780 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1780 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1780 = line-bound≡ B₃₉ A₃₉ₗ1780 9 refl

--   叶 1781: 路径 (12, 10, 9, 7, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1781 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1781 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1781 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1781 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1781 fzero fzero = refl
orth₃₉ₗ1781 fzero (fsuc fzero) = refl
orth₃₉ₗ1781 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1781 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1781 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1781 = line-bound≡ B₃₉ A₃₉ₗ1781 9 refl

--   叶 1782: 路径 (12, 10, 9, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1782 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1782 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1782 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1782 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1782 fzero fzero = refl
orth₃₉ₗ1782 fzero (fsuc fzero) = refl
orth₃₉ₗ1782 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1782 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1782 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1782 = line-bound≡ B₃₉ A₃₉ₗ1782 9 refl

--   叶 1783: 路径 (12, 10, 9, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1783 : Fin 3 → Fin 1
s₃₉ₗ1783 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1784: 路径 (12, 10, 9, 7, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1784 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1784 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1784 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1784 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1784 fzero fzero = refl
orth₃₉ₗ1784 fzero (fsuc fzero) = refl
orth₃₉ₗ1784 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1784 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1784 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1784 = line-bound≡ B₃₉ A₃₉ₗ1784 9 refl

--   叶 1785: 路径 (12, 10, 9, 7, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1785 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1785 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1785 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1785 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1785 fzero fzero = refl
orth₃₉ₗ1785 fzero (fsuc fzero) = refl
orth₃₉ₗ1785 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1785 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1785 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1785 = line-bound≡ B₃₉ A₃₉ₗ1785 9 refl

--   叶 1786: 路径 (12, 10, 9, 7, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1786 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1786 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1786 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1786 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1786 fzero fzero = refl
orth₃₉ₗ1786 fzero (fsuc fzero) = refl
orth₃₉ₗ1786 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1786 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1786 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1786 = line-bound≡ B₃₉ A₃₉ₗ1786 9 refl

--   叶 1787: 路径 (12, 10, 9, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1787 : Fin 3 → Fin 1
s₃₉ₗ1787 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1788: 路径 (12, 10, 9, 7, 4, 4, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1788 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1788 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1788 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1788 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1788 fzero fzero = refl
orth₃₉ₗ1788 fzero (fsuc fzero) = refl
orth₃₉ₗ1788 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1788 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1788 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1788 = line-bound≡ B₃₉ A₃₉ₗ1788 9 refl

--   叶 1789: 路径 (12, 10, 9, 7, 4, 4, 2), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1789 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1789 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1789 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1789 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1789 fzero fzero = refl
orth₃₉ₗ1789 fzero (fsuc fzero) = refl
orth₃₉ₗ1789 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1789 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1789 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1789 = line-bound≡ B₃₉ A₃₉ₗ1789 9 refl

--   叶 1790: 路径 (12, 10, 9, 7, 4, 4, 3), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1790 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1790 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1790 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1790 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1790 fzero fzero = refl
orth₃₉ₗ1790 fzero (fsuc fzero) = refl
orth₃₉ₗ1790 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1790 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1790 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1790 = line-bound≡ B₃₉ A₃₉ₗ1790 9 refl

--   叶 1791: 路径 (12, 10, 9, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1791 : Fin 3 → Fin 1
s₃₉ₗ1791 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1792: 路径 (12, 10, 9, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1792 : Fin 1 → Fin 1
s₃₉ₗ1792 = (λ { fzero → fzero })

--   叶 1793: 路径 (12, 10, 9, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1793 : Fin 1 → Fin 1
s₃₉ₗ1793 = (λ { fzero → fzero })

--   叶 1794: 路径 (12, 10, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1794 : Fin 2 → Fin 1
s₃₉ₗ1794 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1795: 路径 (12, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1795 : Fin 3 → Fin 1
s₃₉ₗ1795 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1796: 路径 (12, 10, 9, 8, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1796 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1796 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1796 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1796 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1796 fzero fzero = refl
orth₃₉ₗ1796 fzero (fsuc fzero) = refl
orth₃₉ₗ1796 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1796 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1796 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1796 = line-bound≡ B₃₉ A₃₉ₗ1796 9 refl

--   叶 1797: 路径 (12, 10, 9, 8, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1797 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1797 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1797 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1797 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1797 fzero fzero = refl
orth₃₉ₗ1797 fzero (fsuc fzero) = refl
orth₃₉ₗ1797 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1797 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1797 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1797 = line-bound≡ B₃₉ A₃₉ₗ1797 9 refl

--   叶 1798: 路径 (12, 10, 9, 8, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1798 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1798 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1798 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1798 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1798 fzero fzero = refl
orth₃₉ₗ1798 fzero (fsuc fzero) = refl
orth₃₉ₗ1798 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1798 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1798 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1798 = line-bound≡ B₃₉ A₃₉ₗ1798 9 refl

--   叶 1799: 路径 (12, 10, 9, 8, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1799 : Fin 3 → Fin 1
s₃₉ₗ1799 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1800: 路径 (12, 10, 9, 8, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1800 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1800 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1800 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1800 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1800 fzero fzero = refl
orth₃₉ₗ1800 fzero (fsuc fzero) = refl
orth₃₉ₗ1800 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1800 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1800 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1800 = line-bound≡ B₃₉ A₃₉ₗ1800 9 refl

--   叶 1801: 路径 (12, 10, 9, 8, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1801 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1801 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1801 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1801 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1801 fzero fzero = refl
orth₃₉ₗ1801 fzero (fsuc fzero) = refl
orth₃₉ₗ1801 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1801 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1801 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1801 = line-bound≡ B₃₉ A₃₉ₗ1801 9 refl

--   叶 1802: 路径 (12, 10, 9, 8, 4, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1802 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1802 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1802 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1802 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1802 fzero fzero = refl
orth₃₉ₗ1802 fzero (fsuc fzero) = refl
orth₃₉ₗ1802 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1802 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1802 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1802 = line-bound≡ B₃₉ A₃₉ₗ1802 9 refl

--   叶 1803: 路径 (12, 10, 9, 8, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1803 : Fin 3 → Fin 1
s₃₉ₗ1803 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1804: 路径 (12, 10, 9, 8, 4, 4, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1804 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1804 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1804 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1804 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1804 fzero fzero = refl
orth₃₉ₗ1804 fzero (fsuc fzero) = refl
orth₃₉ₗ1804 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1804 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1804 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1804 = line-bound≡ B₃₉ A₃₉ₗ1804 9 refl

--   叶 1805: 路径 (12, 10, 9, 8, 4, 4, 2), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1805 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1805 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1805 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1805 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1805 fzero fzero = refl
orth₃₉ₗ1805 fzero (fsuc fzero) = refl
orth₃₉ₗ1805 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1805 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1805 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1805 = line-bound≡ B₃₉ A₃₉ₗ1805 9 refl

--   叶 1806: 路径 (12, 10, 9, 8, 4, 4, 3), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1806 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1806 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1806 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1806 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1806 fzero fzero = refl
orth₃₉ₗ1806 fzero (fsuc fzero) = refl
orth₃₉ₗ1806 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1806 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1806 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1806 = line-bound≡ B₃₉ A₃₉ₗ1806 9 refl

--   叶 1807: 路径 (12, 10, 9, 8, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1807 : Fin 3 → Fin 1
s₃₉ₗ1807 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1808: 路径 (12, 10, 9, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1808 : Fin 1 → Fin 1
s₃₉ₗ1808 = (λ { fzero → fzero })

--   叶 1809: 路径 (12, 10, 9, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1809 : Fin 1 → Fin 1
s₃₉ₗ1809 = (λ { fzero → fzero })

--   叶 1810: 路径 (12, 10, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1810 : Fin 3 → Fin 1
s₃₉ₗ1810 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1811: 路径 (12, 10, 9, 8, 7, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1811 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1811 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1811 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1811 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1811 fzero fzero = refl
orth₃₉ₗ1811 fzero (fsuc fzero) = refl
orth₃₉ₗ1811 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1811 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1811 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1811 = line-bound≡ B₃₉ A₃₉ₗ1811 9 refl

--   叶 1812: 路径 (12, 10, 9, 8, 7, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1812 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1812 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1812 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1812 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1812 fzero fzero = refl
orth₃₉ₗ1812 fzero (fsuc fzero) = refl
orth₃₉ₗ1812 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1812 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1812 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1812 = line-bound≡ B₃₉ A₃₉ₗ1812 9 refl

--   叶 1813: 路径 (12, 10, 9, 8, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1813 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1813 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1813 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1813 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1813 fzero fzero = refl
orth₃₉ₗ1813 fzero (fsuc fzero) = refl
orth₃₉ₗ1813 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1813 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1813 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1813 = line-bound≡ B₃₉ A₃₉ₗ1813 9 refl

--   叶 1814: 路径 (12, 10, 9, 8, 7, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1814 : Fin 3 → Fin 1
s₃₉ₗ1814 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1815: 路径 (12, 10, 9, 8, 7, 4, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1815 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1815 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1815 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1815 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1815 fzero fzero = refl
orth₃₉ₗ1815 fzero (fsuc fzero) = refl
orth₃₉ₗ1815 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1815 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1815 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1815 = line-bound≡ B₃₉ A₃₉ₗ1815 9 refl

--   叶 1816: 路径 (12, 10, 9, 8, 7, 4, 2), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1816 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1816 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1816 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1816 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1816 fzero fzero = refl
orth₃₉ₗ1816 fzero (fsuc fzero) = refl
orth₃₉ₗ1816 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1816 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1816 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1816 = line-bound≡ B₃₉ A₃₉ₗ1816 9 refl

--   叶 1817: 路径 (12, 10, 9, 8, 7, 4, 3), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1817 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1817 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1817 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1817 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1817 fzero fzero = refl
orth₃₉ₗ1817 fzero (fsuc fzero) = refl
orth₃₉ₗ1817 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1817 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1817 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1817 = line-bound≡ B₃₉ A₃₉ₗ1817 9 refl

--   叶 1818: 路径 (12, 10, 9, 8, 7, 4, 4, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1818 : Fin 3 → Fin 1
s₃₉ₗ1818 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1819: 路径 (12, 10, 9, 8, 7, 4, 4, 1), 选格 [0, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1819 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1819 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1819 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1819 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1819 fzero fzero = refl
orth₃₉ₗ1819 fzero (fsuc fzero) = refl
orth₃₉ₗ1819 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1819 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1819 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1819 = line-bound≡ B₃₉ A₃₉ₗ1819 9 refl

--   叶 1820: 路径 (12, 10, 9, 8, 7, 4, 4, 2), 选格 [1, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1820 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1820 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1820 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1820 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1820 fzero fzero = refl
orth₃₉ₗ1820 fzero (fsuc fzero) = refl
orth₃₉ₗ1820 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1820 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1820 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1820 = line-bound≡ B₃₉ A₃₉ₗ1820 9 refl

--   叶 1821: 路径 (12, 10, 9, 8, 7, 4, 4, 3), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1821 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1821 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ1821 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1821 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1821 fzero fzero = refl
orth₃₉ₗ1821 fzero (fsuc fzero) = refl
orth₃₉ₗ1821 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1821 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1821 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1821 = line-bound≡ B₃₉ A₃₉ₗ1821 9 refl

--   叶 1822: 路径 (12, 10, 9, 8, 7, 4, 4, 4), 选格 [5, 6, 7], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1822 : Fin 3 → Fin 1
s₃₉ₗ1822 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1823: 路径 (12, 10, 9, 8, 7, 5), 选格 [5], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1823 : Fin 1 → Fin 1
s₃₉ₗ1823 = (λ { fzero → fzero })

--   叶 1824: 路径 (12, 10, 9, 8, 7, 6), 选格 [5], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1824 : Fin 1 → Fin 1
s₃₉ₗ1824 = (λ { fzero → fzero })

--   叶 1825: 路径 (12, 10, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1825 : Fin 2 → Fin 1
s₃₉ₗ1825 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1826: 路径 (12, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1826 : Fin 2 → Fin 1
s₃₉ₗ1826 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1827: 路径 (12, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1827 : Fin 2 → Fin 1
s₃₉ₗ1827 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1828: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₉ₗ1828 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₉ₚ10 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1828 fzero fzero = refl
orth₃₉ₗ1828 fzero (fsuc fzero) = refl
orth₃₉ₗ1828 (fsuc fzero) fzero = refl
orth₃₉ₗ1828 (fsuc fzero) (fsuc fzero) = refl

--   叶 1829: 路径 (12, 11, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1829 : Fin 3 → Fin 1
s₃₉ₗ1829 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1830: 路径 (12, 11, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1830 : Fin 3 → Fin 1
s₃₉ₗ1830 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1831: 路径 (12, 11, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1831 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1831 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1831 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1831 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1831 fzero fzero = refl
orth₃₉ₗ1831 fzero (fsuc fzero) = refl
orth₃₉ₗ1831 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1831 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1831 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1831 = line-bound≡ B₃₉ A₃₉ₗ1831 9 refl

--   叶 1832: 路径 (12, 11, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1832 : Fin 3 → Fin 1
s₃₉ₗ1832 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1833: 路径 (12, 11, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1833 : Fin 3 → Fin 1
s₃₉ₗ1833 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1834: 路径 (12, 11, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1834 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1834 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1834 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1834 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1834 fzero fzero = refl
orth₃₉ₗ1834 fzero (fsuc fzero) = refl
orth₃₉ₗ1834 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1834 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1834 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1834 = line-bound≡ B₃₉ A₃₉ₗ1834 9 refl

--   叶 1835: 路径 (12, 11, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1835 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1835 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1835 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1835 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1835 fzero fzero = refl
orth₃₉ₗ1835 fzero (fsuc fzero) = refl
orth₃₉ₗ1835 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1835 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1835 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1835 = line-bound≡ B₃₉ A₃₉ₗ1835 9 refl

--   叶 1836: 路径 (12, 11, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1836 : Fin 3 → Fin 1
s₃₉ₗ1836 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1837: 路径 (12, 11, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1837 : Fin 3 → Fin 1
s₃₉ₗ1837 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1838: 路径 (12, 11, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1838 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1838 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1838 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1838 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1838 fzero fzero = refl
orth₃₉ₗ1838 fzero (fsuc fzero) = refl
orth₃₉ₗ1838 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1838 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1838 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1838 = line-bound≡ B₃₉ A₃₉ₗ1838 9 refl

--   叶 1839: 路径 (12, 11, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1839 : Fin 3 → Fin 1
s₃₉ₗ1839 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1840: 路径 (12, 11, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1840 : Fin 3 → Fin 1
s₃₉ₗ1840 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1841: 路径 (12, 11, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1841 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1841 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1841 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1841 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1841 fzero fzero = refl
orth₃₉ₗ1841 fzero (fsuc fzero) = refl
orth₃₉ₗ1841 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1841 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1841 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1841 = line-bound≡ B₃₉ A₃₉ₗ1841 9 refl

--   叶 1842: 路径 (12, 11, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1842 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1842 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1842 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1842 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1842 fzero fzero = refl
orth₃₉ₗ1842 fzero (fsuc fzero) = refl
orth₃₉ₗ1842 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1842 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1842 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1842 = line-bound≡ B₃₉ A₃₉ₗ1842 9 refl

--   叶 1843: 路径 (12, 11, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1843 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1843 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1843 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1843 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1843 fzero fzero = refl
orth₃₉ₗ1843 fzero (fsuc fzero) = refl
orth₃₉ₗ1843 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1843 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1843 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1843 = line-bound≡ B₃₉ A₃₉ₗ1843 9 refl

--   叶 1844: 路径 (12, 11, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1844 : Fin 3 → Fin 1
s₃₉ₗ1844 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1845: 路径 (12, 11, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1845 : Fin 3 → Fin 1
s₃₉ₗ1845 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1846: 路径 (12, 11, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1846 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1846 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1846 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1846 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1846 fzero fzero = refl
orth₃₉ₗ1846 fzero (fsuc fzero) = refl
orth₃₉ₗ1846 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1846 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1846 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1846 = line-bound≡ B₃₉ A₃₉ₗ1846 9 refl

--   叶 1847: 路径 (12, 11, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1847 : Fin 3 → Fin 1
s₃₉ₗ1847 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1848: 路径 (12, 11, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1848 : Fin 3 → Fin 1
s₃₉ₗ1848 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1849: 路径 (12, 11, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1849 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1849 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1849 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1849 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1849 fzero fzero = refl
orth₃₉ₗ1849 fzero (fsuc fzero) = refl
orth₃₉ₗ1849 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1849 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1849 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1849 = line-bound≡ B₃₉ A₃₉ₗ1849 9 refl

--   叶 1850: 路径 (12, 11, 4, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1850 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1850 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1850 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1850 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1850 fzero fzero = refl
orth₃₉ₗ1850 fzero (fsuc fzero) = refl
orth₃₉ₗ1850 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1850 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1850 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1850 = line-bound≡ B₃₉ A₃₉ₗ1850 9 refl

--   叶 1851: 路径 (12, 11, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1851 : Fin 3 → Fin 1
s₃₉ₗ1851 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1852: 路径 (12, 11, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1852 : Fin 3 → Fin 1
s₃₉ₗ1852 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1853: 路径 (12, 11, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1853 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1853 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1853 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1853 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1853 fzero fzero = refl
orth₃₉ₗ1853 fzero (fsuc fzero) = refl
orth₃₉ₗ1853 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1853 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1853 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1853 = line-bound≡ B₃₉ A₃₉ₗ1853 9 refl

--   叶 1854: 路径 (12, 11, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1854 : Fin 3 → Fin 1
s₃₉ₗ1854 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1855: 路径 (12, 11, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1855 : Fin 3 → Fin 1
s₃₉ₗ1855 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1856: 路径 (12, 11, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1856 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1856 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1856 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1856 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1856 fzero fzero = refl
orth₃₉ₗ1856 fzero (fsuc fzero) = refl
orth₃₉ₗ1856 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1856 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1856 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1856 = line-bound≡ B₃₉ A₃₉ₗ1856 9 refl

--   叶 1857: 路径 (12, 11, 4, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1857 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1857 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1857 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1857 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1857 fzero fzero = refl
orth₃₉ₗ1857 fzero (fsuc fzero) = refl
orth₃₉ₗ1857 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1857 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1857 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1857 = line-bound≡ B₃₉ A₃₉ₗ1857 9 refl

--   叶 1858: 路径 (12, 11, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1858 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1858 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1858 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1858 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1858 fzero fzero = refl
orth₃₉ₗ1858 fzero (fsuc fzero) = refl
orth₃₉ₗ1858 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1858 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1858 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1858 = line-bound≡ B₃₉ A₃₉ₗ1858 9 refl

--   叶 1859: 路径 (12, 11, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1859 : Fin 3 → Fin 1
s₃₉ₗ1859 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1860: 路径 (12, 11, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1860 : Fin 3 → Fin 1
s₃₉ₗ1860 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1861: 路径 (12, 11, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1861 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1861 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1861 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1861 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1861 fzero fzero = refl
orth₃₉ₗ1861 fzero (fsuc fzero) = refl
orth₃₉ₗ1861 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1861 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1861 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1861 = line-bound≡ B₃₉ A₃₉ₗ1861 9 refl

--   叶 1862: 路径 (12, 11, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1862 : Fin 3 → Fin 1
s₃₉ₗ1862 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1863: 路径 (12, 11, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1863 : Fin 3 → Fin 1
s₃₉ₗ1863 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1864: 路径 (12, 11, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1864 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1864 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1864 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1864 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1864 fzero fzero = refl
orth₃₉ₗ1864 fzero (fsuc fzero) = refl
orth₃₉ₗ1864 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1864 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1864 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1864 = line-bound≡ B₃₉ A₃₉ₗ1864 9 refl

--   叶 1865: 路径 (12, 11, 4, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1865 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1865 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1865 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1865 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1865 fzero fzero = refl
orth₃₉ₗ1865 fzero (fsuc fzero) = refl
orth₃₉ₗ1865 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1865 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1865 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1865 = line-bound≡ B₃₉ A₃₉ₗ1865 9 refl

--   叶 1866: 路径 (12, 11, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1866 : Fin 3 → Fin 1
s₃₉ₗ1866 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1867: 路径 (12, 11, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1867 : Fin 3 → Fin 1
s₃₉ₗ1867 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1868: 路径 (12, 11, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1868 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1868 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1868 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1868 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1868 fzero fzero = refl
orth₃₉ₗ1868 fzero (fsuc fzero) = refl
orth₃₉ₗ1868 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1868 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1868 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1868 = line-bound≡ B₃₉ A₃₉ₗ1868 9 refl

--   叶 1869: 路径 (12, 11, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1869 : Fin 3 → Fin 1
s₃₉ₗ1869 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1870: 路径 (12, 11, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1870 : Fin 3 → Fin 1
s₃₉ₗ1870 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1871: 路径 (12, 11, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1871 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1871 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1871 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1871 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1871 fzero fzero = refl
orth₃₉ₗ1871 fzero (fsuc fzero) = refl
orth₃₉ₗ1871 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1871 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1871 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1871 = line-bound≡ B₃₉ A₃₉ₗ1871 9 refl

--   叶 1872: 路径 (12, 11, 4, 4, 3, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1872 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1872 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1872 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1872 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1872 fzero fzero = refl
orth₃₉ₗ1872 fzero (fsuc fzero) = refl
orth₃₉ₗ1872 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1872 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1872 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1872 = line-bound≡ B₃₉ A₃₉ₗ1872 9 refl

--   叶 1873: 路径 (12, 11, 4, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1873 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1873 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1873 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1873 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1873 fzero fzero = refl
orth₃₉ₗ1873 fzero (fsuc fzero) = refl
orth₃₉ₗ1873 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1873 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1873 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1873 = line-bound≡ B₃₉ A₃₉ₗ1873 9 refl

--   叶 1874: 路径 (12, 11, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1874 : Fin 3 → Fin 1
s₃₉ₗ1874 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1875: 路径 (12, 11, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1875 : Fin 1 → Fin 1
s₃₉ₗ1875 = (λ { fzero → fzero })

--   叶 1876: 路径 (12, 11, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1876 : Fin 1 → Fin 1
s₃₉ₗ1876 = (λ { fzero → fzero })

--   叶 1877: 路径 (12, 11, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1877 : Fin 3 → Fin 1
s₃₉ₗ1877 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1878: 路径 (12, 11, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1878 : Fin 3 → Fin 1
s₃₉ₗ1878 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1879: 路径 (12, 11, 7, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1879 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1879 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1879 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1879 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1879 fzero fzero = refl
orth₃₉ₗ1879 fzero (fsuc fzero) = refl
orth₃₉ₗ1879 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1879 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1879 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1879 = line-bound≡ B₃₉ A₃₉ₗ1879 9 refl

--   叶 1880: 路径 (12, 11, 7, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1880 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1880 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1880 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1880 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1880 fzero fzero = refl
orth₃₉ₗ1880 fzero (fsuc fzero) = refl
orth₃₉ₗ1880 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1880 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1880 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1880 = line-bound≡ B₃₉ A₃₉ₗ1880 9 refl

--   叶 1881: 路径 (12, 11, 7, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1881 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1881 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1881 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1881 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1881 fzero fzero = refl
orth₃₉ₗ1881 fzero (fsuc fzero) = refl
orth₃₉ₗ1881 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1881 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1881 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1881 = line-bound≡ B₃₉ A₃₉ₗ1881 9 refl

--   叶 1882: 路径 (12, 11, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1882 : Fin 3 → Fin 1
s₃₉ₗ1882 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1883: 路径 (12, 11, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1883 : Fin 3 → Fin 1
s₃₉ₗ1883 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1884: 路径 (12, 11, 7, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1884 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1884 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1884 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1884 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1884 fzero fzero = refl
orth₃₉ₗ1884 fzero (fsuc fzero) = refl
orth₃₉ₗ1884 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1884 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1884 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1884 = line-bound≡ B₃₉ A₃₉ₗ1884 9 refl

--   叶 1885: 路径 (12, 11, 7, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1885 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1885 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1885 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1885 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1885 fzero fzero = refl
orth₃₉ₗ1885 fzero (fsuc fzero) = refl
orth₃₉ₗ1885 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1885 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1885 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1885 = line-bound≡ B₃₉ A₃₉ₗ1885 9 refl

--   叶 1886: 路径 (12, 11, 7, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1886 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1886 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1886 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1886 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1886 fzero fzero = refl
orth₃₉ₗ1886 fzero (fsuc fzero) = refl
orth₃₉ₗ1886 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1886 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1886 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1886 = line-bound≡ B₃₉ A₃₉ₗ1886 9 refl

--   叶 1887: 路径 (12, 11, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1887 : Fin 3 → Fin 1
s₃₉ₗ1887 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1888: 路径 (12, 11, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1888 : Fin 3 → Fin 1
s₃₉ₗ1888 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1889: 路径 (12, 11, 7, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1889 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1889 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1889 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1889 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1889 fzero fzero = refl
orth₃₉ₗ1889 fzero (fsuc fzero) = refl
orth₃₉ₗ1889 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1889 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1889 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1889 = line-bound≡ B₃₉ A₃₉ₗ1889 9 refl

--   叶 1890: 路径 (12, 11, 7, 4, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1890 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1890 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1890 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1890 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1890 fzero fzero = refl
orth₃₉ₗ1890 fzero (fsuc fzero) = refl
orth₃₉ₗ1890 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1890 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1890 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1890 = line-bound≡ B₃₉ A₃₉ₗ1890 9 refl

--   叶 1891: 路径 (12, 11, 7, 4, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1891 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1891 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1891 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1891 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1891 fzero fzero = refl
orth₃₉ₗ1891 fzero (fsuc fzero) = refl
orth₃₉ₗ1891 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1891 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1891 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1891 = line-bound≡ B₃₉ A₃₉ₗ1891 9 refl

--   叶 1892: 路径 (12, 11, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1892 : Fin 3 → Fin 1
s₃₉ₗ1892 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1893: 路径 (12, 11, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1893 : Fin 1 → Fin 1
s₃₉ₗ1893 = (λ { fzero → fzero })

--   叶 1894: 路径 (12, 11, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1894 : Fin 1 → Fin 1
s₃₉ₗ1894 = (λ { fzero → fzero })

--   叶 1895: 路径 (12, 11, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1895 : Fin 2 → Fin 1
s₃₉ₗ1895 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1896: 路径 (12, 11, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1896 : Fin 3 → Fin 1
s₃₉ₗ1896 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1897: 路径 (12, 11, 8, 1), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1897 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1897 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1897 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1897 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1897 fzero fzero = refl
orth₃₉ₗ1897 fzero (fsuc fzero) = refl
orth₃₉ₗ1897 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1897 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1897 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1897 = line-bound≡ B₃₉ A₃₉ₗ1897 9 refl

--   叶 1898: 路径 (12, 11, 8, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1898 : Fin 3 → Fin 1
s₃₉ₗ1898 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1899: 路径 (12, 11, 8, 2, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1899 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1899 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1899 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1899 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1899 fzero fzero = refl
orth₃₉ₗ1899 fzero (fsuc fzero) = refl
orth₃₉ₗ1899 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1899 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1899 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1899 = line-bound≡ B₃₉ A₃₉ₗ1899 9 refl

--   叶 1900: 路径 (12, 11, 8, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1900 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1900 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1900 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1900 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1900 fzero fzero = refl
orth₃₉ₗ1900 fzero (fsuc fzero) = refl
orth₃₉ₗ1900 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1900 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1900 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1900 = line-bound≡ B₃₉ A₃₉ₗ1900 9 refl

--   叶 1901: 路径 (12, 11, 8, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1901 : Fin 3 → Fin 1
s₃₉ₗ1901 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1902: 路径 (12, 11, 8, 3, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1902 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1902 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1902 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1902 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1902 fzero fzero = refl
orth₃₉ₗ1902 fzero (fsuc fzero) = refl
orth₃₉ₗ1902 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1902 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1902 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1902 = line-bound≡ B₃₉ A₃₉ₗ1902 9 refl

--   叶 1903: 路径 (12, 11, 8, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1903 : Fin 3 → Fin 1
s₃₉ₗ1903 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1904: 路径 (12, 11, 8, 3, 2, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1904 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1904 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1904 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1904 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1904 fzero fzero = refl
orth₃₉ₗ1904 fzero (fsuc fzero) = refl
orth₃₉ₗ1904 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1904 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1904 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1904 = line-bound≡ B₃₉ A₃₉ₗ1904 9 refl

--   叶 1905: 路径 (12, 11, 8, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1905 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1905 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1905 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1905 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1905 fzero fzero = refl
orth₃₉ₗ1905 fzero (fsuc fzero) = refl
orth₃₉ₗ1905 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1905 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1905 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1905 = line-bound≡ B₃₉ A₃₉ₗ1905 9 refl

--   叶 1906: 路径 (12, 11, 8, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1906 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1906 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1906 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1906 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1906 fzero fzero = refl
orth₃₉ₗ1906 fzero (fsuc fzero) = refl
orth₃₉ₗ1906 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1906 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1906 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1906 = line-bound≡ B₃₉ A₃₉ₗ1906 9 refl

--   叶 1907: 路径 (12, 11, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1907 : Fin 3 → Fin 1
s₃₉ₗ1907 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1908: 路径 (12, 11, 8, 4, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1908 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1908 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1908 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1908 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1908 fzero fzero = refl
orth₃₉ₗ1908 fzero (fsuc fzero) = refl
orth₃₉ₗ1908 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1908 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1908 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1908 = line-bound≡ B₃₉ A₃₉ₗ1908 9 refl

--   叶 1909: 路径 (12, 11, 8, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1909 : Fin 3 → Fin 1
s₃₉ₗ1909 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1910: 路径 (12, 11, 8, 4, 2, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1910 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1910 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1910 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1910 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1910 fzero fzero = refl
orth₃₉ₗ1910 fzero (fsuc fzero) = refl
orth₃₉ₗ1910 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1910 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1910 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1910 = line-bound≡ B₃₉ A₃₉ₗ1910 9 refl

--   叶 1911: 路径 (12, 11, 8, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1911 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1911 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1911 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1911 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1911 fzero fzero = refl
orth₃₉ₗ1911 fzero (fsuc fzero) = refl
orth₃₉ₗ1911 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1911 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1911 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1911 = line-bound≡ B₃₉ A₃₉ₗ1911 9 refl

--   叶 1912: 路径 (12, 11, 8, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1912 : Fin 3 → Fin 1
s₃₉ₗ1912 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1913: 路径 (12, 11, 8, 4, 3, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1913 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1913 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1913 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1913 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1913 fzero fzero = refl
orth₃₉ₗ1913 fzero (fsuc fzero) = refl
orth₃₉ₗ1913 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1913 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1913 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1913 = line-bound≡ B₃₉ A₃₉ₗ1913 9 refl

--   叶 1914: 路径 (12, 11, 8, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1914 : Fin 3 → Fin 1
s₃₉ₗ1914 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1915: 路径 (12, 11, 8, 4, 3, 2, 1), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1915 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1915 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1915 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1915 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1915 fzero fzero = refl
orth₃₉ₗ1915 fzero (fsuc fzero) = refl
orth₃₉ₗ1915 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1915 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1915 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1915 = line-bound≡ B₃₉ A₃₉ₗ1915 9 refl

--   叶 1916: 路径 (12, 11, 8, 4, 3, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1916 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1916 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1916 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1916 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1916 fzero fzero = refl
orth₃₉ₗ1916 fzero (fsuc fzero) = refl
orth₃₉ₗ1916 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1916 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1916 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1916 = line-bound≡ B₃₉ A₃₉ₗ1916 9 refl

--   叶 1917: 路径 (12, 11, 8, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1917 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1917 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1917 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1917 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1917 fzero fzero = refl
orth₃₉ₗ1917 fzero (fsuc fzero) = refl
orth₃₉ₗ1917 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1917 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1917 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1917 = line-bound≡ B₃₉ A₃₉ₗ1917 9 refl

--   叶 1918: 路径 (12, 11, 8, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1918 : Fin 3 → Fin 1
s₃₉ₗ1918 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1919: 路径 (12, 11, 8, 4, 4, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1919 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1919 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1919 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1919 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1919 fzero fzero = refl
orth₃₉ₗ1919 fzero (fsuc fzero) = refl
orth₃₉ₗ1919 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1919 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1919 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1919 = line-bound≡ B₃₉ A₃₉ₗ1919 9 refl

--   叶 1920: 路径 (12, 11, 8, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1920 : Fin 3 → Fin 1
s₃₉ₗ1920 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1921: 路径 (12, 11, 8, 4, 4, 2, 1), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1921 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1921 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1921 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1921 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1921 fzero fzero = refl
orth₃₉ₗ1921 fzero (fsuc fzero) = refl
orth₃₉ₗ1921 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1921 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1921 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1921 = line-bound≡ B₃₉ A₃₉ₗ1921 9 refl

--   叶 1922: 路径 (12, 11, 8, 4, 4, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1922 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1922 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1922 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1922 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1922 fzero fzero = refl
orth₃₉ₗ1922 fzero (fsuc fzero) = refl
orth₃₉ₗ1922 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1922 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1922 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1922 = line-bound≡ B₃₉ A₃₉ₗ1922 9 refl

--   叶 1923: 路径 (12, 11, 8, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1923 : Fin 3 → Fin 1
s₃₉ₗ1923 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1924: 路径 (12, 11, 8, 4, 4, 3, 1), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1924 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1924 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1924 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1924 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1924 fzero fzero = refl
orth₃₉ₗ1924 fzero (fsuc fzero) = refl
orth₃₉ₗ1924 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1924 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1924 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1924 = line-bound≡ B₃₉ A₃₉ₗ1924 9 refl

--   叶 1925: 路径 (12, 11, 8, 4, 4, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1925 : Fin 3 → Fin 1
s₃₉ₗ1925 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1926: 路径 (12, 11, 8, 4, 4, 3, 2, 1), 选格 [1, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1926 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1926 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1926 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1926 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1926 fzero fzero = refl
orth₃₉ₗ1926 fzero (fsuc fzero) = refl
orth₃₉ₗ1926 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1926 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1926 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1926 = line-bound≡ B₃₉ A₃₉ₗ1926 9 refl

--   叶 1927: 路径 (12, 11, 8, 4, 4, 3, 2, 2), 选格 [1, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1927 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1927 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1927 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1927 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1927 fzero fzero = refl
orth₃₉ₗ1927 fzero (fsuc fzero) = refl
orth₃₉ₗ1927 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1927 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1927 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1927 = line-bound≡ B₃₉ A₃₉ₗ1927 9 refl

--   叶 1928: 路径 (12, 11, 8, 4, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1928 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1928 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1928 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1928 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1928 fzero fzero = refl
orth₃₉ₗ1928 fzero (fsuc fzero) = refl
orth₃₉ₗ1928 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1928 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1928 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1928 = line-bound≡ B₃₉ A₃₉ₗ1928 9 refl

--   叶 1929: 路径 (12, 11, 8, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1929 : Fin 3 → Fin 1
s₃₉ₗ1929 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1930: 路径 (12, 11, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1930 : Fin 1 → Fin 1
s₃₉ₗ1930 = (λ { fzero → fzero })

--   叶 1931: 路径 (12, 11, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1931 : Fin 1 → Fin 1
s₃₉ₗ1931 = (λ { fzero → fzero })

--   叶 1932: 路径 (12, 11, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1932 : Fin 3 → Fin 1
s₃₉ₗ1932 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1933: 路径 (12, 11, 8, 7, 1), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1933 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1933 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1933 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1933 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1933 fzero fzero = refl
orth₃₉ₗ1933 fzero (fsuc fzero) = refl
orth₃₉ₗ1933 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1933 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1933 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1933 = line-bound≡ B₃₉ A₃₉ₗ1933 9 refl

--   叶 1934: 路径 (12, 11, 8, 7, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1934 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1934 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1934 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1934 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1934 fzero fzero = refl
orth₃₉ₗ1934 fzero (fsuc fzero) = refl
orth₃₉ₗ1934 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1934 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1934 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1934 = line-bound≡ B₃₉ A₃₉ₗ1934 9 refl

--   叶 1935: 路径 (12, 11, 8, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1935 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1935 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1935 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1935 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1935 fzero fzero = refl
orth₃₉ₗ1935 fzero (fsuc fzero) = refl
orth₃₉ₗ1935 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1935 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1935 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1935 = line-bound≡ B₃₉ A₃₉ₗ1935 9 refl

--   叶 1936: 路径 (12, 11, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1936 : Fin 3 → Fin 1
s₃₉ₗ1936 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1937: 路径 (12, 11, 8, 7, 4, 1), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1937 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1937 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1937 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1937 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1937 fzero fzero = refl
orth₃₉ₗ1937 fzero (fsuc fzero) = refl
orth₃₉ₗ1937 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1937 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1937 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1937 = line-bound≡ B₃₉ A₃₉ₗ1937 9 refl

--   叶 1938: 路径 (12, 11, 8, 7, 4, 2), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1938 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1938 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1938 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1938 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1938 fzero fzero = refl
orth₃₉ₗ1938 fzero (fsuc fzero) = refl
orth₃₉ₗ1938 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1938 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1938 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1938 = line-bound≡ B₃₉ A₃₉ₗ1938 9 refl

--   叶 1939: 路径 (12, 11, 8, 7, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1939 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1939 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1939 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1939 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1939 fzero fzero = refl
orth₃₉ₗ1939 fzero (fsuc fzero) = refl
orth₃₉ₗ1939 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1939 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1939 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1939 = line-bound≡ B₃₉ A₃₉ₗ1939 9 refl

--   叶 1940: 路径 (12, 11, 8, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1940 : Fin 3 → Fin 1
s₃₉ₗ1940 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1941: 路径 (12, 11, 8, 7, 4, 4, 1), 选格 [1, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1941 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1941 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ1941 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1941 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1941 fzero fzero = refl
orth₃₉ₗ1941 fzero (fsuc fzero) = refl
orth₃₉ₗ1941 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1941 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1941 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1941 = line-bound≡ B₃₉ A₃₉ₗ1941 9 refl

--   叶 1942: 路径 (12, 11, 8, 7, 4, 4, 2), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1942 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1942 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1942 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1942 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1942 fzero fzero = refl
orth₃₉ₗ1942 fzero (fsuc fzero) = refl
orth₃₉ₗ1942 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1942 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1942 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1942 = line-bound≡ B₃₉ A₃₉ₗ1942 9 refl

--   叶 1943: 路径 (12, 11, 8, 7, 4, 4, 3), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1943 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1943 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1943 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1943 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1943 fzero fzero = refl
orth₃₉ₗ1943 fzero (fsuc fzero) = refl
orth₃₉ₗ1943 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1943 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1943 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1943 = line-bound≡ B₃₉ A₃₉ₗ1943 9 refl

--   叶 1944: 路径 (12, 11, 8, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1944 : Fin 3 → Fin 1
s₃₉ₗ1944 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1945: 路径 (12, 11, 8, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1945 : Fin 1 → Fin 1
s₃₉ₗ1945 = (λ { fzero → fzero })

--   叶 1946: 路径 (12, 11, 8, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1946 : Fin 1 → Fin 1
s₃₉ₗ1946 = (λ { fzero → fzero })

--   叶 1947: 路径 (12, 11, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1947 : Fin 2 → Fin 1
s₃₉ₗ1947 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1948: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ1948 : Fin 2 → Fin 1
s₃₉ₗ1948 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1949: 路径 (12, 11, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1949 : Fin 3 → Fin 1
s₃₉ₗ1949 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1950: 路径 (12, 11, 9, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1950 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1950 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1950 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1950 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1950 fzero fzero = refl
orth₃₉ₗ1950 fzero (fsuc fzero) = refl
orth₃₉ₗ1950 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1950 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1950 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1950 = line-bound≡ B₃₉ A₃₉ₗ1950 9 refl

--   叶 1951: 路径 (12, 11, 9, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1951 : Fin 3 → Fin 1
s₃₉ₗ1951 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1952: 路径 (12, 11, 9, 2, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1952 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1952 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1952 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1952 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1952 fzero fzero = refl
orth₃₉ₗ1952 fzero (fsuc fzero) = refl
orth₃₉ₗ1952 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1952 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1952 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1952 = line-bound≡ B₃₉ A₃₉ₗ1952 9 refl

--   叶 1953: 路径 (12, 11, 9, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1953 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1953 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1953 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1953 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1953 fzero fzero = refl
orth₃₉ₗ1953 fzero (fsuc fzero) = refl
orth₃₉ₗ1953 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1953 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1953 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1953 = line-bound≡ B₃₉ A₃₉ₗ1953 9 refl

--   叶 1954: 路径 (12, 11, 9, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1954 : Fin 3 → Fin 1
s₃₉ₗ1954 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1955: 路径 (12, 11, 9, 3, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1955 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1955 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1955 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1955 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1955 fzero fzero = refl
orth₃₉ₗ1955 fzero (fsuc fzero) = refl
orth₃₉ₗ1955 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1955 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1955 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1955 = line-bound≡ B₃₉ A₃₉ₗ1955 9 refl

--   叶 1956: 路径 (12, 11, 9, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1956 : Fin 3 → Fin 1
s₃₉ₗ1956 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1957: 路径 (12, 11, 9, 3, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1957 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1957 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1957 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1957 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1957 fzero fzero = refl
orth₃₉ₗ1957 fzero (fsuc fzero) = refl
orth₃₉ₗ1957 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1957 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1957 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1957 = line-bound≡ B₃₉ A₃₉ₗ1957 9 refl

--   叶 1958: 路径 (12, 11, 9, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1958 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1958 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1958 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1958 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1958 fzero fzero = refl
orth₃₉ₗ1958 fzero (fsuc fzero) = refl
orth₃₉ₗ1958 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1958 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1958 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1958 = line-bound≡ B₃₉ A₃₉ₗ1958 9 refl

--   叶 1959: 路径 (12, 11, 9, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1959 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1959 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1959 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1959 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1959 fzero fzero = refl
orth₃₉ₗ1959 fzero (fsuc fzero) = refl
orth₃₉ₗ1959 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1959 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1959 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1959 = line-bound≡ B₃₉ A₃₉ₗ1959 9 refl

--   叶 1960: 路径 (12, 11, 9, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1960 : Fin 3 → Fin 1
s₃₉ₗ1960 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1961: 路径 (12, 11, 9, 4, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1961 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1961 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1961 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1961 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1961 fzero fzero = refl
orth₃₉ₗ1961 fzero (fsuc fzero) = refl
orth₃₉ₗ1961 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1961 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1961 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1961 = line-bound≡ B₃₉ A₃₉ₗ1961 9 refl

--   叶 1962: 路径 (12, 11, 9, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1962 : Fin 3 → Fin 1
s₃₉ₗ1962 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1963: 路径 (12, 11, 9, 4, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1963 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1963 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1963 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1963 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1963 fzero fzero = refl
orth₃₉ₗ1963 fzero (fsuc fzero) = refl
orth₃₉ₗ1963 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1963 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1963 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1963 = line-bound≡ B₃₉ A₃₉ₗ1963 9 refl

--   叶 1964: 路径 (12, 11, 9, 4, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1964 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1964 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1964 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1964 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1964 fzero fzero = refl
orth₃₉ₗ1964 fzero (fsuc fzero) = refl
orth₃₉ₗ1964 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1964 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1964 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1964 = line-bound≡ B₃₉ A₃₉ₗ1964 9 refl

--   叶 1965: 路径 (12, 11, 9, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1965 : Fin 3 → Fin 1
s₃₉ₗ1965 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1966: 路径 (12, 11, 9, 4, 3, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1966 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1966 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1966 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1966 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1966 fzero fzero = refl
orth₃₉ₗ1966 fzero (fsuc fzero) = refl
orth₃₉ₗ1966 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1966 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1966 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1966 = line-bound≡ B₃₉ A₃₉ₗ1966 9 refl

--   叶 1967: 路径 (12, 11, 9, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1967 : Fin 3 → Fin 1
s₃₉ₗ1967 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1968: 路径 (12, 11, 9, 4, 3, 2, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1968 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1968 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1968 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1968 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1968 fzero fzero = refl
orth₃₉ₗ1968 fzero (fsuc fzero) = refl
orth₃₉ₗ1968 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1968 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1968 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1968 = line-bound≡ B₃₉ A₃₉ₗ1968 9 refl

--   叶 1969: 路径 (12, 11, 9, 4, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1969 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1969 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1969 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1969 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1969 fzero fzero = refl
orth₃₉ₗ1969 fzero (fsuc fzero) = refl
orth₃₉ₗ1969 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1969 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1969 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1969 = line-bound≡ B₃₉ A₃₉ₗ1969 9 refl

--   叶 1970: 路径 (12, 11, 9, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1970 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1970 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1970 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1970 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1970 fzero fzero = refl
orth₃₉ₗ1970 fzero (fsuc fzero) = refl
orth₃₉ₗ1970 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1970 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1970 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1970 = line-bound≡ B₃₉ A₃₉ₗ1970 9 refl

--   叶 1971: 路径 (12, 11, 9, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1971 : Fin 3 → Fin 1
s₃₉ₗ1971 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1972: 路径 (12, 11, 9, 4, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1972 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1972 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1972 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1972 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1972 fzero fzero = refl
orth₃₉ₗ1972 fzero (fsuc fzero) = refl
orth₃₉ₗ1972 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1972 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1972 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1972 = line-bound≡ B₃₉ A₃₉ₗ1972 9 refl

--   叶 1973: 路径 (12, 11, 9, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1973 : Fin 3 → Fin 1
s₃₉ₗ1973 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1974: 路径 (12, 11, 9, 4, 4, 2, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1974 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1974 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1974 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1974 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1974 fzero fzero = refl
orth₃₉ₗ1974 fzero (fsuc fzero) = refl
orth₃₉ₗ1974 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1974 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1974 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1974 = line-bound≡ B₃₉ A₃₉ₗ1974 9 refl

--   叶 1975: 路径 (12, 11, 9, 4, 4, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1975 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1975 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1975 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1975 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1975 fzero fzero = refl
orth₃₉ₗ1975 fzero (fsuc fzero) = refl
orth₃₉ₗ1975 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1975 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1975 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1975 = line-bound≡ B₃₉ A₃₉ₗ1975 9 refl

--   叶 1976: 路径 (12, 11, 9, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1976 : Fin 3 → Fin 1
s₃₉ₗ1976 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1977: 路径 (12, 11, 9, 4, 4, 3, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1977 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1977 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1977 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1977 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1977 fzero fzero = refl
orth₃₉ₗ1977 fzero (fsuc fzero) = refl
orth₃₉ₗ1977 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1977 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1977 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1977 = line-bound≡ B₃₉ A₃₉ₗ1977 9 refl

--   叶 1978: 路径 (12, 11, 9, 4, 4, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1978 : Fin 3 → Fin 1
s₃₉ₗ1978 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1979: 路径 (12, 11, 9, 4, 4, 3, 2, 1), 选格 [0, 2, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1979 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1979 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1979 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1979 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1979 fzero fzero = refl
orth₃₉ₗ1979 fzero (fsuc fzero) = refl
orth₃₉ₗ1979 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1979 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1979 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1979 = line-bound≡ B₃₉ A₃₉ₗ1979 9 refl

--   叶 1980: 路径 (12, 11, 9, 4, 4, 3, 2, 2), 选格 [2, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1980 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1980 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ1980 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1980 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1980 fzero fzero = refl
orth₃₉ₗ1980 fzero (fsuc fzero) = refl
orth₃₉ₗ1980 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1980 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1980 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1980 = line-bound≡ B₃₉ A₃₉ₗ1980 9 refl

--   叶 1981: 路径 (12, 11, 9, 4, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1981 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1981 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1981 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1981 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1981 fzero fzero = refl
orth₃₉ₗ1981 fzero (fsuc fzero) = refl
orth₃₉ₗ1981 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1981 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1981 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1981 = line-bound≡ B₃₉ A₃₉ₗ1981 9 refl

--   叶 1982: 路径 (12, 11, 9, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1982 : Fin 3 → Fin 1
s₃₉ₗ1982 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1983: 路径 (12, 11, 9, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1983 : Fin 1 → Fin 1
s₃₉ₗ1983 = (λ { fzero → fzero })

--   叶 1984: 路径 (12, 11, 9, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1984 : Fin 1 → Fin 1
s₃₉ₗ1984 = (λ { fzero → fzero })

--   叶 1985: 路径 (12, 11, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1985 : Fin 3 → Fin 1
s₃₉ₗ1985 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1986: 路径 (12, 11, 9, 7, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1986 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1986 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1986 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1986 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1986 fzero fzero = refl
orth₃₉ₗ1986 fzero (fsuc fzero) = refl
orth₃₉ₗ1986 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1986 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1986 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1986 = line-bound≡ B₃₉ A₃₉ₗ1986 9 refl

--   叶 1987: 路径 (12, 11, 9, 7, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1987 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1987 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1987 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1987 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1987 fzero fzero = refl
orth₃₉ₗ1987 fzero (fsuc fzero) = refl
orth₃₉ₗ1987 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1987 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1987 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1987 = line-bound≡ B₃₉ A₃₉ₗ1987 9 refl

--   叶 1988: 路径 (12, 11, 9, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1988 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1988 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1988 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1988 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ1988 fzero fzero = refl
orth₃₉ₗ1988 fzero (fsuc fzero) = refl
orth₃₉ₗ1988 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1988 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1988 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1988 = line-bound≡ B₃₉ A₃₉ₗ1988 9 refl

--   叶 1989: 路径 (12, 11, 9, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1989 : Fin 3 → Fin 1
s₃₉ₗ1989 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1990: 路径 (12, 11, 9, 7, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1990 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1990 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1990 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1990 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1990 fzero fzero = refl
orth₃₉ₗ1990 fzero (fsuc fzero) = refl
orth₃₉ₗ1990 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1990 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1990 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1990 = line-bound≡ B₃₉ A₃₉ₗ1990 9 refl

--   叶 1991: 路径 (12, 11, 9, 7, 4, 2), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1991 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1991 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1991 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1991 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1991 fzero fzero = refl
orth₃₉ₗ1991 fzero (fsuc fzero) = refl
orth₃₉ₗ1991 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1991 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1991 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1991 = line-bound≡ B₃₉ A₃₉ₗ1991 9 refl

--   叶 1992: 路径 (12, 11, 9, 7, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1992 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1992 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1992 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1992 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ1992 fzero fzero = refl
orth₃₉ₗ1992 fzero (fsuc fzero) = refl
orth₃₉ₗ1992 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1992 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1992 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1992 = line-bound≡ B₃₉ A₃₉ₗ1992 9 refl

--   叶 1993: 路径 (12, 11, 9, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1993 : Fin 3 → Fin 1
s₃₉ₗ1993 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1994: 路径 (12, 11, 9, 7, 4, 4, 1), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1994 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1994 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ1994 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1994 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1994 fzero fzero = refl
orth₃₉ₗ1994 fzero (fsuc fzero) = refl
orth₃₉ₗ1994 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1994 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1994 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1994 = line-bound≡ B₃₉ A₃₉ₗ1994 9 refl

--   叶 1995: 路径 (12, 11, 9, 7, 4, 4, 2), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1995 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1995 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ1995 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1995 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1995 fzero fzero = refl
orth₃₉ₗ1995 fzero (fsuc fzero) = refl
orth₃₉ₗ1995 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1995 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1995 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1995 = line-bound≡ B₃₉ A₃₉ₗ1995 9 refl

--   叶 1996: 路径 (12, 11, 9, 7, 4, 4, 3), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ1996 : Fin 1 → Fin 3 → Trit
A₃₉ₗ1996 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ1996 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ1996 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ1996 fzero fzero = refl
orth₃₉ₗ1996 fzero (fsuc fzero) = refl
orth₃₉ₗ1996 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ1996 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ1996 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ1996 = line-bound≡ B₃₉ A₃₉ₗ1996 9 refl

--   叶 1997: 路径 (12, 11, 9, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1997 : Fin 3 → Fin 1
s₃₉ₗ1997 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1998: 路径 (12, 11, 9, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1998 : Fin 1 → Fin 1
s₃₉ₗ1998 = (λ { fzero → fzero })

--   叶 1999: 路径 (12, 11, 9, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ1999 : Fin 1 → Fin 1
s₃₉ₗ1999 = (λ { fzero → fzero })

--   叶 2000: 路径 (12, 11, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2000 : Fin 2 → Fin 1
s₃₉ₗ2000 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2001: 路径 (12, 11, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2001 : Fin 3 → Fin 1
s₃₉ₗ2001 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2002: 路径 (12, 11, 9, 8, 1), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2002 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2002 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2002 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2002 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2002 fzero fzero = refl
orth₃₉ₗ2002 fzero (fsuc fzero) = refl
orth₃₉ₗ2002 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2002 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2002 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2002 = line-bound≡ B₃₉ A₃₉ₗ2002 9 refl

--   叶 2003: 路径 (12, 11, 9, 8, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2003 : Fin 3 → Fin 1
s₃₉ₗ2003 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2004: 路径 (12, 11, 9, 8, 2, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2004 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2004 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2004 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2004 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2004 fzero fzero = refl
orth₃₉ₗ2004 fzero (fsuc fzero) = refl
orth₃₉ₗ2004 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2004 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2004 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2004 = line-bound≡ B₃₉ A₃₉ₗ2004 9 refl

--   叶 2005: 路径 (12, 11, 9, 8, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2005 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2005 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2005 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2005 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2005 fzero fzero = refl
orth₃₉ₗ2005 fzero (fsuc fzero) = refl
orth₃₉ₗ2005 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2005 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2005 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2005 = line-bound≡ B₃₉ A₃₉ₗ2005 9 refl

--   叶 2006: 路径 (12, 11, 9, 8, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2006 : Fin 3 → Fin 1
s₃₉ₗ2006 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2007: 路径 (12, 11, 9, 8, 3, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2007 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2007 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2007 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2007 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2007 fzero fzero = refl
orth₃₉ₗ2007 fzero (fsuc fzero) = refl
orth₃₉ₗ2007 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2007 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2007 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2007 = line-bound≡ B₃₉ A₃₉ₗ2007 9 refl

--   叶 2008: 路径 (12, 11, 9, 8, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2008 : Fin 3 → Fin 1
s₃₉ₗ2008 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2009: 路径 (12, 11, 9, 8, 3, 2, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2009 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2009 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2009 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2009 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2009 fzero fzero = refl
orth₃₉ₗ2009 fzero (fsuc fzero) = refl
orth₃₉ₗ2009 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2009 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2009 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2009 = line-bound≡ B₃₉ A₃₉ₗ2009 9 refl

--   叶 2010: 路径 (12, 11, 9, 8, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2010 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2010 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2010 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2010 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2010 fzero fzero = refl
orth₃₉ₗ2010 fzero (fsuc fzero) = refl
orth₃₉ₗ2010 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2010 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2010 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2010 = line-bound≡ B₃₉ A₃₉ₗ2010 9 refl

--   叶 2011: 路径 (12, 11, 9, 8, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2011 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2011 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2011 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2011 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2011 fzero fzero = refl
orth₃₉ₗ2011 fzero (fsuc fzero) = refl
orth₃₉ₗ2011 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2011 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2011 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2011 = line-bound≡ B₃₉ A₃₉ₗ2011 9 refl

--   叶 2012: 路径 (12, 11, 9, 8, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2012 : Fin 3 → Fin 1
s₃₉ₗ2012 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2013: 路径 (12, 11, 9, 8, 4, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2013 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2013 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2013 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2013 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2013 fzero fzero = refl
orth₃₉ₗ2013 fzero (fsuc fzero) = refl
orth₃₉ₗ2013 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2013 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2013 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2013 = line-bound≡ B₃₉ A₃₉ₗ2013 9 refl

--   叶 2014: 路径 (12, 11, 9, 8, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2014 : Fin 3 → Fin 1
s₃₉ₗ2014 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2015: 路径 (12, 11, 9, 8, 4, 2, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2015 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2015 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2015 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2015 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2015 fzero fzero = refl
orth₃₉ₗ2015 fzero (fsuc fzero) = refl
orth₃₉ₗ2015 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2015 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2015 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2015 = line-bound≡ B₃₉ A₃₉ₗ2015 9 refl

--   叶 2016: 路径 (12, 11, 9, 8, 4, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2016 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2016 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2016 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2016 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2016 fzero fzero = refl
orth₃₉ₗ2016 fzero (fsuc fzero) = refl
orth₃₉ₗ2016 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2016 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2016 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2016 = line-bound≡ B₃₉ A₃₉ₗ2016 9 refl

--   叶 2017: 路径 (12, 11, 9, 8, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2017 : Fin 3 → Fin 1
s₃₉ₗ2017 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2018: 路径 (12, 11, 9, 8, 4, 3, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2018 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2018 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2018 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2018 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2018 fzero fzero = refl
orth₃₉ₗ2018 fzero (fsuc fzero) = refl
orth₃₉ₗ2018 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2018 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2018 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2018 = line-bound≡ B₃₉ A₃₉ₗ2018 9 refl

--   叶 2019: 路径 (12, 11, 9, 8, 4, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2019 : Fin 3 → Fin 1
s₃₉ₗ2019 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2020: 路径 (12, 11, 9, 8, 4, 3, 2, 1), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2020 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2020 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2020 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2020 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2020 fzero fzero = refl
orth₃₉ₗ2020 fzero (fsuc fzero) = refl
orth₃₉ₗ2020 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2020 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2020 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2020 = line-bound≡ B₃₉ A₃₉ₗ2020 9 refl

--   叶 2021: 路径 (12, 11, 9, 8, 4, 3, 2, 2), 选格 [2, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2021 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2021 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2021 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2021 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2021 fzero fzero = refl
orth₃₉ₗ2021 fzero (fsuc fzero) = refl
orth₃₉ₗ2021 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2021 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2021 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2021 = line-bound≡ B₃₉ A₃₉ₗ2021 9 refl

--   叶 2022: 路径 (12, 11, 9, 8, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2022 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2022 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2022 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2022 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2022 fzero fzero = refl
orth₃₉ₗ2022 fzero (fsuc fzero) = refl
orth₃₉ₗ2022 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2022 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2022 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2022 = line-bound≡ B₃₉ A₃₉ₗ2022 9 refl

--   叶 2023: 路径 (12, 11, 9, 8, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2023 : Fin 3 → Fin 1
s₃₉ₗ2023 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2024: 路径 (12, 11, 9, 8, 4, 4, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2024 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2024 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2024 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2024 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2024 fzero fzero = refl
orth₃₉ₗ2024 fzero (fsuc fzero) = refl
orth₃₉ₗ2024 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2024 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2024 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2024 = line-bound≡ B₃₉ A₃₉ₗ2024 9 refl

--   叶 2025: 路径 (12, 11, 9, 8, 4, 4, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2025 : Fin 3 → Fin 1
s₃₉ₗ2025 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2026: 路径 (12, 11, 9, 8, 4, 4, 2, 1), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2026 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2026 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2026 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2026 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2026 fzero fzero = refl
orth₃₉ₗ2026 fzero (fsuc fzero) = refl
orth₃₉ₗ2026 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2026 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2026 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2026 = line-bound≡ B₃₉ A₃₉ₗ2026 9 refl

--   叶 2027: 路径 (12, 11, 9, 8, 4, 4, 2, 2), 选格 [2, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2027 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2027 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2027 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2027 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2027 fzero fzero = refl
orth₃₉ₗ2027 fzero (fsuc fzero) = refl
orth₃₉ₗ2027 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2027 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2027 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2027 = line-bound≡ B₃₉ A₃₉ₗ2027 9 refl

--   叶 2028: 路径 (12, 11, 9, 8, 4, 4, 3, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2028 : Fin 3 → Fin 1
s₃₉ₗ2028 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2029: 路径 (12, 11, 9, 8, 4, 4, 3, 1), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2029 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2029 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2029 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2029 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2029 fzero fzero = refl
orth₃₉ₗ2029 fzero (fsuc fzero) = refl
orth₃₉ₗ2029 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2029 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2029 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2029 = line-bound≡ B₃₉ A₃₉ₗ2029 9 refl

--   叶 2030: 路径 (12, 11, 9, 8, 4, 4, 3, 2, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2030 : Fin 3 → Fin 1
s₃₉ₗ2030 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2031: 路径 (12, 11, 9, 8, 4, 4, 3, 2, 1), 选格 [1, 3, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2031 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2031 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2031 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2031 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2031 fzero fzero = refl
orth₃₉ₗ2031 fzero (fsuc fzero) = refl
orth₃₉ₗ2031 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2031 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2031 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2031 = line-bound≡ B₃₉ A₃₉ₗ2031 9 refl

--   叶 2032: 路径 (12, 11, 9, 8, 4, 4, 3, 2, 2), 选格 [2, 7, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2032 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2032 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2032 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2032 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2032 fzero fzero = refl
orth₃₉ₗ2032 fzero (fsuc fzero) = refl
orth₃₉ₗ2032 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2032 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2032 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2032 = line-bound≡ B₃₉ A₃₉ₗ2032 9 refl

--   叶 2033: 路径 (12, 11, 9, 8, 4, 4, 3, 3), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2033 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2033 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2033 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2033 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2033 fzero fzero = refl
orth₃₉ₗ2033 fzero (fsuc fzero) = refl
orth₃₉ₗ2033 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2033 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2033 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2033 = line-bound≡ B₃₉ A₃₉ₗ2033 9 refl

--   叶 2034: 路径 (12, 11, 9, 8, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2034 : Fin 3 → Fin 1
s₃₉ₗ2034 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2035: 路径 (12, 11, 9, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2035 : Fin 1 → Fin 1
s₃₉ₗ2035 = (λ { fzero → fzero })

--   叶 2036: 路径 (12, 11, 9, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2036 : Fin 1 → Fin 1
s₃₉ₗ2036 = (λ { fzero → fzero })

--   叶 2037: 路径 (12, 11, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2037 : Fin 3 → Fin 1
s₃₉ₗ2037 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2038: 路径 (12, 11, 9, 8, 7, 1), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2038 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2038 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2038 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2038 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2038 fzero fzero = refl
orth₃₉ₗ2038 fzero (fsuc fzero) = refl
orth₃₉ₗ2038 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2038 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2038 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2038 = line-bound≡ B₃₉ A₃₉ₗ2038 9 refl

--   叶 2039: 路径 (12, 11, 9, 8, 7, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2039 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2039 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2039 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2039 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2039 fzero fzero = refl
orth₃₉ₗ2039 fzero (fsuc fzero) = refl
orth₃₉ₗ2039 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2039 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2039 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2039 = line-bound≡ B₃₉ A₃₉ₗ2039 9 refl

--   叶 2040: 路径 (12, 11, 9, 8, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2040 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2040 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2040 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2040 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2040 fzero fzero = refl
orth₃₉ₗ2040 fzero (fsuc fzero) = refl
orth₃₉ₗ2040 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2040 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2040 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2040 = line-bound≡ B₃₉ A₃₉ₗ2040 9 refl

--   叶 2041: 路径 (12, 11, 9, 8, 7, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2041 : Fin 3 → Fin 1
s₃₉ₗ2041 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2042: 路径 (12, 11, 9, 8, 7, 4, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2042 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2042 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2042 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2042 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2042 fzero fzero = refl
orth₃₉ₗ2042 fzero (fsuc fzero) = refl
orth₃₉ₗ2042 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2042 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2042 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2042 = line-bound≡ B₃₉ A₃₉ₗ2042 9 refl

--   叶 2043: 路径 (12, 11, 9, 8, 7, 4, 2), 选格 [1, 4, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2043 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2043 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2043 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2043 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2043 fzero fzero = refl
orth₃₉ₗ2043 fzero (fsuc fzero) = refl
orth₃₉ₗ2043 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2043 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2043 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2043 = line-bound≡ B₃₉ A₃₉ₗ2043 9 refl

--   叶 2044: 路径 (12, 11, 9, 8, 7, 4, 3), 选格 [0, 4, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2044 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2044 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2044 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2044 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2044 fzero fzero = refl
orth₃₉ₗ2044 fzero (fsuc fzero) = refl
orth₃₉ₗ2044 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2044 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2044 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2044 = line-bound≡ B₃₉ A₃₉ₗ2044 9 refl

--   叶 2045: 路径 (12, 11, 9, 8, 7, 4, 4, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2045 : Fin 3 → Fin 1
s₃₉ₗ2045 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2046: 路径 (12, 11, 9, 8, 7, 4, 4, 1), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2046 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2046 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2046 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2046 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2046 fzero fzero = refl
orth₃₉ₗ2046 fzero (fsuc fzero) = refl
orth₃₉ₗ2046 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2046 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2046 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2046 = line-bound≡ B₃₉ A₃₉ₗ2046 9 refl

--   叶 2047: 路径 (12, 11, 9, 8, 7, 4, 4, 2), 选格 [1, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2047 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2047 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2047 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2047 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2047 fzero fzero = refl
orth₃₉ₗ2047 fzero (fsuc fzero) = refl
orth₃₉ₗ2047 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2047 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2047 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2047 = line-bound≡ B₃₉ A₃₉ₗ2047 9 refl

--   叶 2048: 路径 (12, 11, 9, 8, 7, 4, 4, 3), 选格 [0, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2048 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2048 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2048 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2048 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2048 fzero fzero = refl
orth₃₉ₗ2048 fzero (fsuc fzero) = refl
orth₃₉ₗ2048 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2048 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2048 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2048 = line-bound≡ B₃₉ A₃₉ₗ2048 9 refl

--   叶 2049: 路径 (12, 11, 9, 8, 7, 4, 4, 4), 选格 [5, 6, 7], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2049 : Fin 3 → Fin 1
s₃₉ₗ2049 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2050: 路径 (12, 11, 9, 8, 7, 5), 选格 [5], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2050 : Fin 1 → Fin 1
s₃₉ₗ2050 = (λ { fzero → fzero })

--   叶 2051: 路径 (12, 11, 9, 8, 7, 6), 选格 [5], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2051 : Fin 1 → Fin 1
s₃₉ₗ2051 = (λ { fzero → fzero })

--   叶 2052: 路径 (12, 11, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2052 : Fin 2 → Fin 1
s₃₉ₗ2052 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2053: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2053 : Fin 2 → Fin 1
s₃₉ₗ2053 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2054: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2054 : Fin 2 → Fin 1
s₃₉ₗ2054 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2055: 路径 (12, 11, 10, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2055 : Fin 3 → Fin 1
s₃₉ₗ2055 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2056: 路径 (12, 11, 10, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2056 : Fin 3 → Fin 1
s₃₉ₗ2056 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2057: 路径 (12, 11, 10, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2057 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2057 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2057 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2057 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2057 fzero fzero = refl
orth₃₉ₗ2057 fzero (fsuc fzero) = refl
orth₃₉ₗ2057 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2057 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2057 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2057 = line-bound≡ B₃₉ A₃₉ₗ2057 9 refl

--   叶 2058: 路径 (12, 11, 10, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2058 : Fin 3 → Fin 1
s₃₉ₗ2058 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2059: 路径 (12, 11, 10, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2059 : Fin 3 → Fin 1
s₃₉ₗ2059 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2060: 路径 (12, 11, 10, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2060 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2060 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2060 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2060 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2060 fzero fzero = refl
orth₃₉ₗ2060 fzero (fsuc fzero) = refl
orth₃₉ₗ2060 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2060 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2060 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2060 = line-bound≡ B₃₉ A₃₉ₗ2060 9 refl

--   叶 2061: 路径 (12, 11, 10, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2061 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2061 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2061 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2061 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2061 fzero fzero = refl
orth₃₉ₗ2061 fzero (fsuc fzero) = refl
orth₃₉ₗ2061 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2061 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2061 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2061 = line-bound≡ B₃₉ A₃₉ₗ2061 9 refl

--   叶 2062: 路径 (12, 11, 10, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2062 : Fin 3 → Fin 1
s₃₉ₗ2062 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2063: 路径 (12, 11, 10, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2063 : Fin 3 → Fin 1
s₃₉ₗ2063 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2064: 路径 (12, 11, 10, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2064 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2064 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2064 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2064 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2064 fzero fzero = refl
orth₃₉ₗ2064 fzero (fsuc fzero) = refl
orth₃₉ₗ2064 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2064 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2064 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2064 = line-bound≡ B₃₉ A₃₉ₗ2064 9 refl

--   叶 2065: 路径 (12, 11, 10, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2065 : Fin 3 → Fin 1
s₃₉ₗ2065 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2066: 路径 (12, 11, 10, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2066 : Fin 3 → Fin 1
s₃₉ₗ2066 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2067: 路径 (12, 11, 10, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2067 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2067 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2067 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2067 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2067 fzero fzero = refl
orth₃₉ₗ2067 fzero (fsuc fzero) = refl
orth₃₉ₗ2067 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2067 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2067 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2067 = line-bound≡ B₃₉ A₃₉ₗ2067 9 refl

--   叶 2068: 路径 (12, 11, 10, 3, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2068 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2068 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2068 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2068 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2068 fzero fzero = refl
orth₃₉ₗ2068 fzero (fsuc fzero) = refl
orth₃₉ₗ2068 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2068 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2068 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2068 = line-bound≡ B₃₉ A₃₉ₗ2068 9 refl

--   叶 2069: 路径 (12, 11, 10, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2069 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2069 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2069 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2069 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2069 fzero fzero = refl
orth₃₉ₗ2069 fzero (fsuc fzero) = refl
orth₃₉ₗ2069 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2069 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2069 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2069 = line-bound≡ B₃₉ A₃₉ₗ2069 9 refl

--   叶 2070: 路径 (12, 11, 10, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2070 : Fin 3 → Fin 1
s₃₉ₗ2070 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2071: 路径 (12, 11, 10, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2071 : Fin 3 → Fin 1
s₃₉ₗ2071 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2072: 路径 (12, 11, 10, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2072 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2072 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2072 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2072 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2072 fzero fzero = refl
orth₃₉ₗ2072 fzero (fsuc fzero) = refl
orth₃₉ₗ2072 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2072 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2072 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2072 = line-bound≡ B₃₉ A₃₉ₗ2072 9 refl

--   叶 2073: 路径 (12, 11, 10, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2073 : Fin 3 → Fin 1
s₃₉ₗ2073 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2074: 路径 (12, 11, 10, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2074 : Fin 3 → Fin 1
s₃₉ₗ2074 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2075: 路径 (12, 11, 10, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2075 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2075 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2075 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2075 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2075 fzero fzero = refl
orth₃₉ₗ2075 fzero (fsuc fzero) = refl
orth₃₉ₗ2075 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2075 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2075 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2075 = line-bound≡ B₃₉ A₃₉ₗ2075 9 refl

--   叶 2076: 路径 (12, 11, 10, 4, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2076 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2076 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2076 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2076 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2076 fzero fzero = refl
orth₃₉ₗ2076 fzero (fsuc fzero) = refl
orth₃₉ₗ2076 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2076 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2076 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2076 = line-bound≡ B₃₉ A₃₉ₗ2076 9 refl

--   叶 2077: 路径 (12, 11, 10, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2077 : Fin 3 → Fin 1
s₃₉ₗ2077 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2078: 路径 (12, 11, 10, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2078 : Fin 3 → Fin 1
s₃₉ₗ2078 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2079: 路径 (12, 11, 10, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2079 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2079 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2079 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2079 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2079 fzero fzero = refl
orth₃₉ₗ2079 fzero (fsuc fzero) = refl
orth₃₉ₗ2079 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2079 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2079 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2079 = line-bound≡ B₃₉ A₃₉ₗ2079 9 refl

--   叶 2080: 路径 (12, 11, 10, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2080 : Fin 3 → Fin 1
s₃₉ₗ2080 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2081: 路径 (12, 11, 10, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2081 : Fin 3 → Fin 1
s₃₉ₗ2081 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2082: 路径 (12, 11, 10, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2082 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2082 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2082 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2082 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2082 fzero fzero = refl
orth₃₉ₗ2082 fzero (fsuc fzero) = refl
orth₃₉ₗ2082 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2082 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2082 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2082 = line-bound≡ B₃₉ A₃₉ₗ2082 9 refl

--   叶 2083: 路径 (12, 11, 10, 4, 3, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2083 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2083 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2083 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2083 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2083 fzero fzero = refl
orth₃₉ₗ2083 fzero (fsuc fzero) = refl
orth₃₉ₗ2083 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2083 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2083 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2083 = line-bound≡ B₃₉ A₃₉ₗ2083 9 refl

--   叶 2084: 路径 (12, 11, 10, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2084 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2084 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2084 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2084 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2084 fzero fzero = refl
orth₃₉ₗ2084 fzero (fsuc fzero) = refl
orth₃₉ₗ2084 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2084 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2084 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2084 = line-bound≡ B₃₉ A₃₉ₗ2084 9 refl

--   叶 2085: 路径 (12, 11, 10, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2085 : Fin 3 → Fin 1
s₃₉ₗ2085 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2086: 路径 (12, 11, 10, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2086 : Fin 3 → Fin 1
s₃₉ₗ2086 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2087: 路径 (12, 11, 10, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2087 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2087 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2087 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2087 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2087 fzero fzero = refl
orth₃₉ₗ2087 fzero (fsuc fzero) = refl
orth₃₉ₗ2087 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2087 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2087 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2087 = line-bound≡ B₃₉ A₃₉ₗ2087 9 refl

--   叶 2088: 路径 (12, 11, 10, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2088 : Fin 3 → Fin 1
s₃₉ₗ2088 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2089: 路径 (12, 11, 10, 4, 4, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2089 : Fin 3 → Fin 1
s₃₉ₗ2089 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2090: 路径 (12, 11, 10, 4, 4, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2090 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2090 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2090 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2090 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2090 fzero fzero = refl
orth₃₉ₗ2090 fzero (fsuc fzero) = refl
orth₃₉ₗ2090 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2090 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2090 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2090 = line-bound≡ B₃₉ A₃₉ₗ2090 9 refl

--   叶 2091: 路径 (12, 11, 10, 4, 4, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2091 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2091 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2091 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2091 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2091 fzero fzero = refl
orth₃₉ₗ2091 fzero (fsuc fzero) = refl
orth₃₉ₗ2091 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2091 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2091 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2091 = line-bound≡ B₃₉ A₃₉ₗ2091 9 refl

--   叶 2092: 路径 (12, 11, 10, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2092 : Fin 3 → Fin 1
s₃₉ₗ2092 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2093: 路径 (12, 11, 10, 4, 4, 3, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2093 : Fin 3 → Fin 1
s₃₉ₗ2093 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2094: 路径 (12, 11, 10, 4, 4, 3, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2094 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2094 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2094 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2094 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2094 fzero fzero = refl
orth₃₉ₗ2094 fzero (fsuc fzero) = refl
orth₃₉ₗ2094 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2094 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2094 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2094 = line-bound≡ B₃₉ A₃₉ₗ2094 9 refl

--   叶 2095: 路径 (12, 11, 10, 4, 4, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2095 : Fin 3 → Fin 1
s₃₉ₗ2095 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2096: 路径 (12, 11, 10, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2096 : Fin 3 → Fin 1
s₃₉ₗ2096 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2097: 路径 (12, 11, 10, 4, 4, 3, 2, 1, 1), 选格 [0, 7, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2097 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2097 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2097 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2097 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2097 fzero fzero = refl
orth₃₉ₗ2097 fzero (fsuc fzero) = refl
orth₃₉ₗ2097 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2097 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2097 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2097 = line-bound≡ B₃₉ A₃₉ₗ2097 9 refl

--   叶 2098: 路径 (12, 11, 10, 4, 4, 3, 2, 2), 选格 [2, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2098 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2098 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2098 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2098 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2098 fzero fzero = refl
orth₃₉ₗ2098 fzero (fsuc fzero) = refl
orth₃₉ₗ2098 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2098 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2098 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2098 = line-bound≡ B₃₉ A₃₉ₗ2098 9 refl

--   叶 2099: 路径 (12, 11, 10, 4, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2099 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2099 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2099 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2099 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2099 fzero fzero = refl
orth₃₉ₗ2099 fzero (fsuc fzero) = refl
orth₃₉ₗ2099 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2099 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2099 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2099 = line-bound≡ B₃₉ A₃₉ₗ2099 9 refl

--   叶 2100: 路径 (12, 11, 10, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2100 : Fin 3 → Fin 1
s₃₉ₗ2100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2101: 路径 (12, 11, 10, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2101 : Fin 1 → Fin 1
s₃₉ₗ2101 = (λ { fzero → fzero })

--   叶 2102: 路径 (12, 11, 10, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2102 : Fin 1 → Fin 1
s₃₉ₗ2102 = (λ { fzero → fzero })

--   叶 2103: 路径 (12, 11, 10, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2103 : Fin 3 → Fin 1
s₃₉ₗ2103 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2104: 路径 (12, 11, 10, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2104 : Fin 3 → Fin 1
s₃₉ₗ2104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2105: 路径 (12, 11, 10, 7, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2105 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2105 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2105 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2105 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2105 fzero fzero = refl
orth₃₉ₗ2105 fzero (fsuc fzero) = refl
orth₃₉ₗ2105 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2105 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2105 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2105 = line-bound≡ B₃₉ A₃₉ₗ2105 9 refl

--   叶 2106: 路径 (12, 11, 10, 7, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2106 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2106 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2106 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2106 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2106 fzero fzero = refl
orth₃₉ₗ2106 fzero (fsuc fzero) = refl
orth₃₉ₗ2106 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2106 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2106 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2106 = line-bound≡ B₃₉ A₃₉ₗ2106 9 refl

--   叶 2107: 路径 (12, 11, 10, 7, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2107 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2107 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2107 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2107 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2107 fzero fzero = refl
orth₃₉ₗ2107 fzero (fsuc fzero) = refl
orth₃₉ₗ2107 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2107 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2107 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2107 = line-bound≡ B₃₉ A₃₉ₗ2107 9 refl

--   叶 2108: 路径 (12, 11, 10, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2108 : Fin 3 → Fin 1
s₃₉ₗ2108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2109: 路径 (12, 11, 10, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2109 : Fin 3 → Fin 1
s₃₉ₗ2109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2110: 路径 (12, 11, 10, 7, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2110 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2110 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2110 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2110 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2110 fzero fzero = refl
orth₃₉ₗ2110 fzero (fsuc fzero) = refl
orth₃₉ₗ2110 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2110 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2110 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2110 = line-bound≡ B₃₉ A₃₉ₗ2110 9 refl

--   叶 2111: 路径 (12, 11, 10, 7, 4, 2), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2111 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2111 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2111 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2111 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2111 fzero fzero = refl
orth₃₉ₗ2111 fzero (fsuc fzero) = refl
orth₃₉ₗ2111 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2111 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2111 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2111 = line-bound≡ B₃₉ A₃₉ₗ2111 9 refl

--   叶 2112: 路径 (12, 11, 10, 7, 4, 3), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2112 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2112 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2112 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2112 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2112 fzero fzero = refl
orth₃₉ₗ2112 fzero (fsuc fzero) = refl
orth₃₉ₗ2112 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2112 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2112 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2112 = line-bound≡ B₃₉ A₃₉ₗ2112 9 refl

--   叶 2113: 路径 (12, 11, 10, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2113 : Fin 3 → Fin 1
s₃₉ₗ2113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2114: 路径 (12, 11, 10, 7, 4, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2114 : Fin 3 → Fin 1
s₃₉ₗ2114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2115: 路径 (12, 11, 10, 7, 4, 4, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2115 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2115 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2115 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2115 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2115 fzero fzero = refl
orth₃₉ₗ2115 fzero (fsuc fzero) = refl
orth₃₉ₗ2115 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2115 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2115 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2115 = line-bound≡ B₃₉ A₃₉ₗ2115 9 refl

--   叶 2116: 路径 (12, 11, 10, 7, 4, 4, 2), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2116 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2116 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2116 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2116 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2116 fzero fzero = refl
orth₃₉ₗ2116 fzero (fsuc fzero) = refl
orth₃₉ₗ2116 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2116 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2116 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2116 = line-bound≡ B₃₉ A₃₉ₗ2116 9 refl

--   叶 2117: 路径 (12, 11, 10, 7, 4, 4, 3), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2117 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2117 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2117 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2117 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2117 fzero fzero = refl
orth₃₉ₗ2117 fzero (fsuc fzero) = refl
orth₃₉ₗ2117 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2117 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2117 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2117 = line-bound≡ B₃₉ A₃₉ₗ2117 9 refl

--   叶 2118: 路径 (12, 11, 10, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2118 : Fin 3 → Fin 1
s₃₉ₗ2118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2119: 路径 (12, 11, 10, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2119 : Fin 1 → Fin 1
s₃₉ₗ2119 = (λ { fzero → fzero })

--   叶 2120: 路径 (12, 11, 10, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2120 : Fin 1 → Fin 1
s₃₉ₗ2120 = (λ { fzero → fzero })

--   叶 2121: 路径 (12, 11, 10, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2121 : Fin 2 → Fin 1
s₃₉ₗ2121 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2122: 路径 (12, 11, 10, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2122 : Fin 3 → Fin 1
s₃₉ₗ2122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2123: 路径 (12, 11, 10, 8, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2123 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2123 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2123 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2123 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2123 fzero fzero = refl
orth₃₉ₗ2123 fzero (fsuc fzero) = refl
orth₃₉ₗ2123 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2123 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2123 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2123 = line-bound≡ B₃₉ A₃₉ₗ2123 9 refl

--   叶 2124: 路径 (12, 11, 10, 8, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2124 : Fin 3 → Fin 1
s₃₉ₗ2124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2125: 路径 (12, 11, 10, 8, 2, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2125 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2125 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2125 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2125 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2125 fzero fzero = refl
orth₃₉ₗ2125 fzero (fsuc fzero) = refl
orth₃₉ₗ2125 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2125 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2125 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2125 = line-bound≡ B₃₉ A₃₉ₗ2125 9 refl

--   叶 2126: 路径 (12, 11, 10, 8, 2, 2), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2126 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2126 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2126 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2126 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2126 fzero fzero = refl
orth₃₉ₗ2126 fzero (fsuc fzero) = refl
orth₃₉ₗ2126 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2126 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2126 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2126 = line-bound≡ B₃₉ A₃₉ₗ2126 9 refl

--   叶 2127: 路径 (12, 11, 10, 8, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2127 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2127 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2127 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2127 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2127 fzero fzero = refl
orth₃₉ₗ2127 fzero (fsuc fzero) = refl
orth₃₉ₗ2127 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2127 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2127 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2127 = line-bound≡ B₃₉ A₃₉ₗ2127 9 refl

--   叶 2128: 路径 (12, 11, 10, 8, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2128 : Fin 3 → Fin 1
s₃₉ₗ2128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2129: 路径 (12, 11, 10, 8, 4, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2129 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2129 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2129 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2129 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2129 fzero fzero = refl
orth₃₉ₗ2129 fzero (fsuc fzero) = refl
orth₃₉ₗ2129 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2129 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2129 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2129 = line-bound≡ B₃₉ A₃₉ₗ2129 9 refl

--   叶 2130: 路径 (12, 11, 10, 8, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2130 : Fin 3 → Fin 1
s₃₉ₗ2130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2131: 路径 (12, 11, 10, 8, 4, 2, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2131 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2131 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2131 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2131 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2131 fzero fzero = refl
orth₃₉ₗ2131 fzero (fsuc fzero) = refl
orth₃₉ₗ2131 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2131 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2131 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2131 = line-bound≡ B₃₉ A₃₉ₗ2131 9 refl

--   叶 2132: 路径 (12, 11, 10, 8, 4, 2, 2), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2132 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2132 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2132 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2132 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2132 fzero fzero = refl
orth₃₉ₗ2132 fzero (fsuc fzero) = refl
orth₃₉ₗ2132 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2132 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2132 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2132 = line-bound≡ B₃₉ A₃₉ₗ2132 9 refl

--   叶 2133: 路径 (12, 11, 10, 8, 4, 3), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2133 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2133 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2133 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2133 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2133 fzero fzero = refl
orth₃₉ₗ2133 fzero (fsuc fzero) = refl
orth₃₉ₗ2133 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2133 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2133 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2133 = line-bound≡ B₃₉ A₃₉ₗ2133 9 refl

--   叶 2134: 路径 (12, 11, 10, 8, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2134 : Fin 3 → Fin 1
s₃₉ₗ2134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2135: 路径 (12, 11, 10, 8, 4, 4, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2135 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2135 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2135 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2135 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2135 fzero fzero = refl
orth₃₉ₗ2135 fzero (fsuc fzero) = refl
orth₃₉ₗ2135 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2135 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2135 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2135 = line-bound≡ B₃₉ A₃₉ₗ2135 9 refl

--   叶 2136: 路径 (12, 11, 10, 8, 4, 4, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2136 : Fin 3 → Fin 1
s₃₉ₗ2136 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2137: 路径 (12, 11, 10, 8, 4, 4, 2, 1), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2137 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2137 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2137 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2137 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2137 fzero fzero = refl
orth₃₉ₗ2137 fzero (fsuc fzero) = refl
orth₃₉ₗ2137 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2137 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2137 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2137 = line-bound≡ B₃₉ A₃₉ₗ2137 9 refl

--   叶 2138: 路径 (12, 11, 10, 8, 4, 4, 2, 2), 选格 [2, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2138 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2138 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2138 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2138 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2138 fzero fzero = refl
orth₃₉ₗ2138 fzero (fsuc fzero) = refl
orth₃₉ₗ2138 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2138 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2138 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2138 = line-bound≡ B₃₉ A₃₉ₗ2138 9 refl

--   叶 2139: 路径 (12, 11, 10, 8, 4, 4, 3), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2139 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2139 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2139 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2139 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2139 fzero fzero = refl
orth₃₉ₗ2139 fzero (fsuc fzero) = refl
orth₃₉ₗ2139 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2139 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2139 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2139 = line-bound≡ B₃₉ A₃₉ₗ2139 9 refl

--   叶 2140: 路径 (12, 11, 10, 8, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2140 : Fin 3 → Fin 1
s₃₉ₗ2140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2141: 路径 (12, 11, 10, 8, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2141 : Fin 1 → Fin 1
s₃₉ₗ2141 = (λ { fzero → fzero })

--   叶 2142: 路径 (12, 11, 10, 8, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2142 : Fin 1 → Fin 1
s₃₉ₗ2142 = (λ { fzero → fzero })

--   叶 2143: 路径 (12, 11, 10, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2143 : Fin 3 → Fin 1
s₃₉ₗ2143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2144: 路径 (12, 11, 10, 8, 7, 1), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2144 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2144 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2144 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2144 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2144 fzero fzero = refl
orth₃₉ₗ2144 fzero (fsuc fzero) = refl
orth₃₉ₗ2144 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2144 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2144 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2144 = line-bound≡ B₃₉ A₃₉ₗ2144 9 refl

--   叶 2145: 路径 (12, 11, 10, 8, 7, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2145 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2145 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2145 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2145 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2145 fzero fzero = refl
orth₃₉ₗ2145 fzero (fsuc fzero) = refl
orth₃₉ₗ2145 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2145 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2145 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2145 = line-bound≡ B₃₉ A₃₉ₗ2145 9 refl

--   叶 2146: 路径 (12, 11, 10, 8, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2146 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2146 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2146 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2146 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2146 fzero fzero = refl
orth₃₉ₗ2146 fzero (fsuc fzero) = refl
orth₃₉ₗ2146 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2146 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2146 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2146 = line-bound≡ B₃₉ A₃₉ₗ2146 9 refl

--   叶 2147: 路径 (12, 11, 10, 8, 7, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2147 : Fin 3 → Fin 1
s₃₉ₗ2147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2148: 路径 (12, 11, 10, 8, 7, 4, 1), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2148 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2148 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2148 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2148 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2148 fzero fzero = refl
orth₃₉ₗ2148 fzero (fsuc fzero) = refl
orth₃₉ₗ2148 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2148 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2148 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2148 = line-bound≡ B₃₉ A₃₉ₗ2148 9 refl

--   叶 2149: 路径 (12, 11, 10, 8, 7, 4, 2), 选格 [1, 4, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2149 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2149 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2149 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2149 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2149 fzero fzero = refl
orth₃₉ₗ2149 fzero (fsuc fzero) = refl
orth₃₉ₗ2149 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2149 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2149 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2149 = line-bound≡ B₃₉ A₃₉ₗ2149 9 refl

--   叶 2150: 路径 (12, 11, 10, 8, 7, 4, 3), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2150 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2150 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2150 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2150 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2150 fzero fzero = refl
orth₃₉ₗ2150 fzero (fsuc fzero) = refl
orth₃₉ₗ2150 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2150 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2150 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2150 = line-bound≡ B₃₉ A₃₉ₗ2150 9 refl

--   叶 2151: 路径 (12, 11, 10, 8, 7, 4, 4, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2151 : Fin 3 → Fin 1
s₃₉ₗ2151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2152: 路径 (12, 11, 10, 8, 7, 4, 4, 1), 选格 [1, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2152 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2152 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2152 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2152 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2152 fzero fzero = refl
orth₃₉ₗ2152 fzero (fsuc fzero) = refl
orth₃₉ₗ2152 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2152 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2152 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2152 = line-bound≡ B₃₉ A₃₉ₗ2152 9 refl

--   叶 2153: 路径 (12, 11, 10, 8, 7, 4, 4, 2), 选格 [1, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2153 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2153 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ2153 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2153 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2153 fzero fzero = refl
orth₃₉ₗ2153 fzero (fsuc fzero) = refl
orth₃₉ₗ2153 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2153 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2153 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2153 = line-bound≡ B₃₉ A₃₉ₗ2153 9 refl

--   叶 2154: 路径 (12, 11, 10, 8, 7, 4, 4, 3), 选格 [2, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2154 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2154 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2154 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2154 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2154 fzero fzero = refl
orth₃₉ₗ2154 fzero (fsuc fzero) = refl
orth₃₉ₗ2154 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2154 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2154 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2154 = line-bound≡ B₃₉ A₃₉ₗ2154 9 refl

--   叶 2155: 路径 (12, 11, 10, 8, 7, 4, 4, 4), 选格 [5, 6, 7], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2155 : Fin 3 → Fin 1
s₃₉ₗ2155 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2156: 路径 (12, 11, 10, 8, 7, 5), 选格 [5], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2156 : Fin 1 → Fin 1
s₃₉ₗ2156 = (λ { fzero → fzero })

--   叶 2157: 路径 (12, 11, 10, 8, 7, 6), 选格 [5], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2157 : Fin 1 → Fin 1
s₃₉ₗ2157 = (λ { fzero → fzero })

--   叶 2158: 路径 (12, 11, 10, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2158 : Fin 2 → Fin 1
s₃₉ₗ2158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2159: 路径 (12, 11, 10, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2159 : Fin 2 → Fin 1
s₃₉ₗ2159 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2160: 路径 (12, 11, 10, 9, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2160 : Fin 3 → Fin 1
s₃₉ₗ2160 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2161: 路径 (12, 11, 10, 9, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2161 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2161 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2161 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2161 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2161 fzero fzero = refl
orth₃₉ₗ2161 fzero (fsuc fzero) = refl
orth₃₉ₗ2161 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2161 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2161 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2161 = line-bound≡ B₃₉ A₃₉ₗ2161 9 refl

--   叶 2162: 路径 (12, 11, 10, 9, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2162 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2162 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2162 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2162 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2162 fzero fzero = refl
orth₃₉ₗ2162 fzero (fsuc fzero) = refl
orth₃₉ₗ2162 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2162 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2162 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2162 = line-bound≡ B₃₉ A₃₉ₗ2162 9 refl

--   叶 2163: 路径 (12, 11, 10, 9, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2163 : Fin 3 → Fin 1
s₃₉ₗ2163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2164: 路径 (12, 11, 10, 9, 3, 1), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2164 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2164 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2164 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2164 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2164 fzero fzero = refl
orth₃₉ₗ2164 fzero (fsuc fzero) = refl
orth₃₉ₗ2164 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2164 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2164 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2164 = line-bound≡ B₃₉ A₃₉ₗ2164 9 refl

--   叶 2165: 路径 (12, 11, 10, 9, 3, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2165 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2165 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2165 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2165 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2165 fzero fzero = refl
orth₃₉ₗ2165 fzero (fsuc fzero) = refl
orth₃₉ₗ2165 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2165 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2165 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2165 = line-bound≡ B₃₉ A₃₉ₗ2165 9 refl

--   叶 2166: 路径 (12, 11, 10, 9, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2166 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2166 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2166 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2166 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2166 fzero fzero = refl
orth₃₉ₗ2166 fzero (fsuc fzero) = refl
orth₃₉ₗ2166 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2166 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2166 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2166 = line-bound≡ B₃₉ A₃₉ₗ2166 9 refl

--   叶 2167: 路径 (12, 11, 10, 9, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2167 : Fin 3 → Fin 1
s₃₉ₗ2167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2168: 路径 (12, 11, 10, 9, 4, 1), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2168 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2168 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2168 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2168 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2168 fzero fzero = refl
orth₃₉ₗ2168 fzero (fsuc fzero) = refl
orth₃₉ₗ2168 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2168 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2168 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2168 = line-bound≡ B₃₉ A₃₉ₗ2168 9 refl

--   叶 2169: 路径 (12, 11, 10, 9, 4, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2169 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2169 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2169 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2169 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2169 fzero fzero = refl
orth₃₉ₗ2169 fzero (fsuc fzero) = refl
orth₃₉ₗ2169 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2169 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2169 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2169 = line-bound≡ B₃₉ A₃₉ₗ2169 9 refl

--   叶 2170: 路径 (12, 11, 10, 9, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2170 : Fin 3 → Fin 1
s₃₉ₗ2170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2171: 路径 (12, 11, 10, 9, 4, 3, 1), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2171 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2171 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2171 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2171 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2171 fzero fzero = refl
orth₃₉ₗ2171 fzero (fsuc fzero) = refl
orth₃₉ₗ2171 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2171 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2171 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2171 = line-bound≡ B₃₉ A₃₉ₗ2171 9 refl

--   叶 2172: 路径 (12, 11, 10, 9, 4, 3, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2172 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2172 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2172 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2172 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2172 fzero fzero = refl
orth₃₉ₗ2172 fzero (fsuc fzero) = refl
orth₃₉ₗ2172 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2172 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2172 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2172 = line-bound≡ B₃₉ A₃₉ₗ2172 9 refl

--   叶 2173: 路径 (12, 11, 10, 9, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2173 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2173 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2173 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2173 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2173 fzero fzero = refl
orth₃₉ₗ2173 fzero (fsuc fzero) = refl
orth₃₉ₗ2173 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2173 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2173 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2173 = line-bound≡ B₃₉ A₃₉ₗ2173 9 refl

--   叶 2174: 路径 (12, 11, 10, 9, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2174 : Fin 3 → Fin 1
s₃₉ₗ2174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2175: 路径 (12, 11, 10, 9, 4, 4, 1), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2175 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2175 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2175 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2175 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2175 fzero fzero = refl
orth₃₉ₗ2175 fzero (fsuc fzero) = refl
orth₃₉ₗ2175 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2175 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2175 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2175 = line-bound≡ B₃₉ A₃₉ₗ2175 9 refl

--   叶 2176: 路径 (12, 11, 10, 9, 4, 4, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2176 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2176 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2176 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2176 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2176 fzero fzero = refl
orth₃₉ₗ2176 fzero (fsuc fzero) = refl
orth₃₉ₗ2176 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2176 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2176 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2176 = line-bound≡ B₃₉ A₃₉ₗ2176 9 refl

--   叶 2177: 路径 (12, 11, 10, 9, 4, 4, 3, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2177 : Fin 3 → Fin 1
s₃₉ₗ2177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2178: 路径 (12, 11, 10, 9, 4, 4, 3, 1), 选格 [0, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2178 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2178 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2178 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2178 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2178 fzero fzero = refl
orth₃₉ₗ2178 fzero (fsuc fzero) = refl
orth₃₉ₗ2178 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2178 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2178 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2178 = line-bound≡ B₃₉ A₃₉ₗ2178 9 refl

--   叶 2179: 路径 (12, 11, 10, 9, 4, 4, 3, 2), 选格 [2, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2179 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2179 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2179 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2179 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2179 fzero fzero = refl
orth₃₉ₗ2179 fzero (fsuc fzero) = refl
orth₃₉ₗ2179 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2179 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2179 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2179 = line-bound≡ B₃₉ A₃₉ₗ2179 9 refl

--   叶 2180: 路径 (12, 11, 10, 9, 4, 4, 3, 3), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2180 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2180 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2180 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2180 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2180 fzero fzero = refl
orth₃₉ₗ2180 fzero (fsuc fzero) = refl
orth₃₉ₗ2180 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2180 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2180 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2180 = line-bound≡ B₃₉ A₃₉ₗ2180 9 refl

--   叶 2181: 路径 (12, 11, 10, 9, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2181 : Fin 3 → Fin 1
s₃₉ₗ2181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2182: 路径 (12, 11, 10, 9, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2182 : Fin 1 → Fin 1
s₃₉ₗ2182 = (λ { fzero → fzero })

--   叶 2183: 路径 (12, 11, 10, 9, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2183 : Fin 1 → Fin 1
s₃₉ₗ2183 = (λ { fzero → fzero })

--   叶 2184: 路径 (12, 11, 10, 9, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2184 : Fin 3 → Fin 1
s₃₉ₗ2184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2185: 路径 (12, 11, 10, 9, 7, 1), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2185 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2185 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2185 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2185 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2185 fzero fzero = refl
orth₃₉ₗ2185 fzero (fsuc fzero) = refl
orth₃₉ₗ2185 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2185 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2185 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2185 = line-bound≡ B₃₉ A₃₉ₗ2185 9 refl

--   叶 2186: 路径 (12, 11, 10, 9, 7, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2186 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2186 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2186 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2186 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2186 fzero fzero = refl
orth₃₉ₗ2186 fzero (fsuc fzero) = refl
orth₃₉ₗ2186 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2186 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2186 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2186 = line-bound≡ B₃₉ A₃₉ₗ2186 9 refl

--   叶 2187: 路径 (12, 11, 10, 9, 7, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2187 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2187 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2187 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2187 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2187 fzero fzero = refl
orth₃₉ₗ2187 fzero (fsuc fzero) = refl
orth₃₉ₗ2187 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2187 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2187 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2187 = line-bound≡ B₃₉ A₃₉ₗ2187 9 refl

--   叶 2188: 路径 (12, 11, 10, 9, 7, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2188 : Fin 3 → Fin 1
s₃₉ₗ2188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2189: 路径 (12, 11, 10, 9, 7, 4, 1), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2189 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2189 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2189 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2189 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2189 fzero fzero = refl
orth₃₉ₗ2189 fzero (fsuc fzero) = refl
orth₃₉ₗ2189 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2189 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2189 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2189 = line-bound≡ B₃₉ A₃₉ₗ2189 9 refl

--   叶 2190: 路径 (12, 11, 10, 9, 7, 4, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2190 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2190 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2190 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2190 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2190 fzero fzero = refl
orth₃₉ₗ2190 fzero (fsuc fzero) = refl
orth₃₉ₗ2190 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2190 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2190 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2190 = line-bound≡ B₃₉ A₃₉ₗ2190 9 refl

--   叶 2191: 路径 (12, 11, 10, 9, 7, 4, 3), 选格 [0, 4, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2191 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2191 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2191 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2191 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2191 fzero fzero = refl
orth₃₉ₗ2191 fzero (fsuc fzero) = refl
orth₃₉ₗ2191 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2191 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2191 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2191 = line-bound≡ B₃₉ A₃₉ₗ2191 9 refl

--   叶 2192: 路径 (12, 11, 10, 9, 7, 4, 4, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2192 : Fin 3 → Fin 1
s₃₉ₗ2192 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2193: 路径 (12, 11, 10, 9, 7, 4, 4, 1), 选格 [0, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2193 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2193 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2193 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2193 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2193 fzero fzero = refl
orth₃₉ₗ2193 fzero (fsuc fzero) = refl
orth₃₉ₗ2193 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2193 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2193 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2193 = line-bound≡ B₃₉ A₃₉ₗ2193 9 refl

--   叶 2194: 路径 (12, 11, 10, 9, 7, 4, 4, 2), 选格 [2, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2194 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2194 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2194 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2194 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2194 fzero fzero = refl
orth₃₉ₗ2194 fzero (fsuc fzero) = refl
orth₃₉ₗ2194 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2194 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2194 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2194 = line-bound≡ B₃₉ A₃₉ₗ2194 9 refl

--   叶 2195: 路径 (12, 11, 10, 9, 7, 4, 4, 3), 选格 [0, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2195 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2195 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2195 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2195 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2195 fzero fzero = refl
orth₃₉ₗ2195 fzero (fsuc fzero) = refl
orth₃₉ₗ2195 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2195 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2195 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2195 = line-bound≡ B₃₉ A₃₉ₗ2195 9 refl

--   叶 2196: 路径 (12, 11, 10, 9, 7, 4, 4, 4), 选格 [5, 6, 7], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2196 : Fin 3 → Fin 1
s₃₉ₗ2196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2197: 路径 (12, 11, 10, 9, 7, 5), 选格 [5], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2197 : Fin 1 → Fin 1
s₃₉ₗ2197 = (λ { fzero → fzero })

--   叶 2198: 路径 (12, 11, 10, 9, 7, 6), 选格 [5], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2198 : Fin 1 → Fin 1
s₃₉ₗ2198 = (λ { fzero → fzero })

--   叶 2199: 路径 (12, 11, 10, 9, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2199 : Fin 2 → Fin 1
s₃₉ₗ2199 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2200: 路径 (12, 11, 10, 9, 8, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2200 : Fin 3 → Fin 1
s₃₉ₗ2200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2201: 路径 (12, 11, 10, 9, 8, 1), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2201 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2201 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2201 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2201 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2201 fzero fzero = refl
orth₃₉ₗ2201 fzero (fsuc fzero) = refl
orth₃₉ₗ2201 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2201 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2201 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2201 = line-bound≡ B₃₉ A₃₉ₗ2201 9 refl

--   叶 2202: 路径 (12, 11, 10, 9, 8, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2202 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2202 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2202 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2202 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2202 fzero fzero = refl
orth₃₉ₗ2202 fzero (fsuc fzero) = refl
orth₃₉ₗ2202 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2202 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2202 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2202 = line-bound≡ B₃₉ A₃₉ₗ2202 9 refl

--   叶 2203: 路径 (12, 11, 10, 9, 8, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2203 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2203 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2203 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2203 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2203 fzero fzero = refl
orth₃₉ₗ2203 fzero (fsuc fzero) = refl
orth₃₉ₗ2203 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2203 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2203 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2203 = line-bound≡ B₃₉ A₃₉ₗ2203 9 refl

--   叶 2204: 路径 (12, 11, 10, 9, 8, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2204 : Fin 3 → Fin 1
s₃₉ₗ2204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2205: 路径 (12, 11, 10, 9, 8, 4, 1), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2205 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2205 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2205 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2205 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2205 fzero fzero = refl
orth₃₉ₗ2205 fzero (fsuc fzero) = refl
orth₃₉ₗ2205 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2205 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2205 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2205 = line-bound≡ B₃₉ A₃₉ₗ2205 9 refl

--   叶 2206: 路径 (12, 11, 10, 9, 8, 4, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2206 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2206 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2206 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2206 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2206 fzero fzero = refl
orth₃₉ₗ2206 fzero (fsuc fzero) = refl
orth₃₉ₗ2206 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2206 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2206 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2206 = line-bound≡ B₃₉ A₃₉ₗ2206 9 refl

--   叶 2207: 路径 (12, 11, 10, 9, 8, 4, 3), 选格 [2, 4, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2207 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2207 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2207 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2207 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ2207 fzero fzero = refl
orth₃₉ₗ2207 fzero (fsuc fzero) = refl
orth₃₉ₗ2207 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2207 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2207 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2207 = line-bound≡ B₃₉ A₃₉ₗ2207 9 refl

--   叶 2208: 路径 (12, 11, 10, 9, 8, 4, 4, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2208 : Fin 3 → Fin 1
s₃₉ₗ2208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2209: 路径 (12, 11, 10, 9, 8, 4, 4, 1), 选格 [1, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2209 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2209 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2209 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2209 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2209 fzero fzero = refl
orth₃₉ₗ2209 fzero (fsuc fzero) = refl
orth₃₉ₗ2209 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2209 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2209 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2209 = line-bound≡ B₃₉ A₃₉ₗ2209 9 refl

--   叶 2210: 路径 (12, 11, 10, 9, 8, 4, 4, 2), 选格 [2, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2210 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2210 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2210 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2210 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2210 fzero fzero = refl
orth₃₉ₗ2210 fzero (fsuc fzero) = refl
orth₃₉ₗ2210 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2210 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2210 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2210 = line-bound≡ B₃₉ A₃₉ₗ2210 9 refl

--   叶 2211: 路径 (12, 11, 10, 9, 8, 4, 4, 3), 选格 [2, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2211 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2211 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2211 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2211 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2211 fzero fzero = refl
orth₃₉ₗ2211 fzero (fsuc fzero) = refl
orth₃₉ₗ2211 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2211 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2211 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2211 = line-bound≡ B₃₉ A₃₉ₗ2211 9 refl

--   叶 2212: 路径 (12, 11, 10, 9, 8, 4, 4, 4), 选格 [5, 6, 7], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2212 : Fin 3 → Fin 1
s₃₉ₗ2212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2213: 路径 (12, 11, 10, 9, 8, 5), 选格 [5], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2213 : Fin 1 → Fin 1
s₃₉ₗ2213 = (λ { fzero → fzero })

--   叶 2214: 路径 (12, 11, 10, 9, 8, 6), 选格 [5], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2214 : Fin 1 → Fin 1
s₃₉ₗ2214 = (λ { fzero → fzero })

--   叶 2215: 路径 (12, 11, 10, 9, 8, 7, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2215 : Fin 3 → Fin 1
s₃₉ₗ2215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2216: 路径 (12, 11, 10, 9, 8, 7, 1), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2216 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2216 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2216 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2216 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2216 fzero fzero = refl
orth₃₉ₗ2216 fzero (fsuc fzero) = refl
orth₃₉ₗ2216 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2216 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2216 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2216 = line-bound≡ B₃₉ A₃₉ₗ2216 9 refl

--   叶 2217: 路径 (12, 11, 10, 9, 8, 7, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2217 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2217 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2217 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2217 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2217 fzero fzero = refl
orth₃₉ₗ2217 fzero (fsuc fzero) = refl
orth₃₉ₗ2217 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2217 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2217 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2217 = line-bound≡ B₃₉ A₃₉ₗ2217 9 refl

--   叶 2218: 路径 (12, 11, 10, 9, 8, 7, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2218 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2218 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ2218 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2218 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2218 fzero fzero = refl
orth₃₉ₗ2218 fzero (fsuc fzero) = refl
orth₃₉ₗ2218 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2218 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2218 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2218 = line-bound≡ B₃₉ A₃₉ₗ2218 9 refl

--   叶 2219: 路径 (12, 11, 10, 9, 8, 7, 4, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2219 : Fin 3 → Fin 1
s₃₉ₗ2219 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2220: 路径 (12, 11, 10, 9, 8, 7, 4, 1), 选格 [1, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2220 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2220 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ2220 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2220 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2220 fzero fzero = refl
orth₃₉ₗ2220 fzero (fsuc fzero) = refl
orth₃₉ₗ2220 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2220 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2220 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2220 = line-bound≡ B₃₉ A₃₉ₗ2220 9 refl

--   叶 2221: 路径 (12, 11, 10, 9, 8, 7, 4, 2), 选格 [2, 3, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2221 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2221 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2221 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2221 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2221 fzero fzero = refl
orth₃₉ₗ2221 fzero (fsuc fzero) = refl
orth₃₉ₗ2221 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2221 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2221 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2221 = line-bound≡ B₃₉ A₃₉ₗ2221 9 refl

--   叶 2222: 路径 (12, 11, 10, 9, 8, 7, 4, 3), 选格 [2, 4, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2222 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2222 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2222 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2222 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2222 fzero fzero = refl
orth₃₉ₗ2222 fzero (fsuc fzero) = refl
orth₃₉ₗ2222 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2222 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2222 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2222 = line-bound≡ B₃₉ A₃₉ₗ2222 9 refl

--   叶 2223: 路径 (12, 11, 10, 9, 8, 7, 4, 4, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2223 : Fin 3 → Fin 1
s₃₉ₗ2223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2224: 路径 (12, 11, 10, 9, 8, 7, 4, 4, 1), 选格 [0, 3, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2224 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2224 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ2224 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2224 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2224 fzero fzero = refl
orth₃₉ₗ2224 fzero (fsuc fzero) = refl
orth₃₉ₗ2224 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2224 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2224 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2224 = line-bound≡ B₃₉ A₃₉ₗ2224 9 refl

--   叶 2225: 路径 (12, 11, 10, 9, 8, 7, 4, 4, 2), 选格 [2, 3, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2225 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2225 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ2225 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2225 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2225 fzero fzero = refl
orth₃₉ₗ2225 fzero (fsuc fzero) = refl
orth₃₉ₗ2225 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2225 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2225 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2225 = line-bound≡ B₃₉ A₃₉ₗ2225 9 refl

--   叶 2226: 路径 (12, 11, 10, 9, 8, 7, 4, 4, 3), 选格 [2, 4, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ2226 : Fin 1 → Fin 3 → Trit
A₃₉ₗ2226 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ2226 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ2226 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ2226 fzero fzero = refl
orth₃₉ₗ2226 fzero (fsuc fzero) = refl
orth₃₉ₗ2226 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ2226 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ2226 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ2226 = line-bound≡ B₃₉ A₃₉ₗ2226 9 refl

--   叶 2227: 路径 (12, 11, 10, 9, 8, 7, 4, 4, 4), 选格 [6, 7, 8], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2227 : Fin 3 → Fin 1
s₃₉ₗ2227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2228: 路径 (12, 11, 10, 9, 8, 7, 5), 选格 [6], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2228 : Fin 1 → Fin 1
s₃₉ₗ2228 = (λ { fzero → fzero })

--   叶 2229: 路径 (12, 11, 10, 9, 8, 7, 6), 选格 [6], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ2229 : Fin 1 → Fin 1
s₃₉ₗ2229 = (λ { fzero → fzero })

--   叶 2230: 路径 (12, 11, 10, 9, 8, 7, 7), 选格 [5, 6], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2230 : Fin 2 → Fin 1
s₃₉ₗ2230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2231: 路径 (12, 11, 10, 9, 8, 8), 选格 [4, 5], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2231 : Fin 2 → Fin 1
s₃₉ₗ2231 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2232: 路径 (12, 11, 10, 9, 9), 选格 [3, 4], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ2232 : Fin 2 → Fin 1
s₃₉ₗ2232 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 2233: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₉ₗ2233 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₉ₚ10 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2233 fzero fzero = refl
orth₃₉ₗ2233 fzero (fsuc fzero) = refl
orth₃₉ₗ2233 (fsuc fzero) fzero = refl
orth₃₉ₗ2233 (fsuc fzero) (fsuc fzero) = refl

--   叶 2234: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₃₉ₗ2234 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₉ₚ11 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2234 fzero fzero = refl
orth₃₉ₗ2234 fzero (fsuc fzero) = refl
orth₃₉ₗ2234 (fsuc fzero) fzero = refl
orth₃₉ₗ2234 (fsuc fzero) (fsuc fzero) = refl

--   叶 2235: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 14（backtracking, 10）
orth₃₉ₗ2235 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₉ₚ12 c k) ⊗ (ω₃₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ2235 fzero fzero = refl
orth₃₉ₗ2235 fzero (fsuc fzero) = refl
orth₃₉ₗ2235 (fsuc fzero) fzero = refl
orth₃₉ₗ2235 (fsuc fzero) (fsuc fzero) = refl

sub₃₉k₂t₀ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))
sub₃₉k₂t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₃₉ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₉ₗ2235 10 hyp₃₉ₚ12 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₃₉ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₉ₗ2234 10 hyp₃₉ₚ11 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 2 2 A₃₉ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₉ₗ2233 10 hyp₃₉ₚ10 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2232 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2231 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2229 (λ { fzero → refl }) ≤-refl)
                    , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2228 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , leaf 1 3 A₃₉ₗ2226 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2226 9 hyp₃₉ₗ2226 ≤-refl
                          , leaf 1 3 A₃₉ₗ2225 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2225 9 hyp₃₉ₗ2225 ≤-refl
                          , leaf 1 3 A₃₉ₗ2224 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2224 9 hyp₃₉ₗ2224 ≤-refl
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , leaf 1 3 A₃₉ₗ2222 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2222 9 hyp₃₉ₗ2222 ≤-refl
                       , leaf 1 3 A₃₉ₗ2221 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2221 9 hyp₃₉ₗ2221 ≤-refl
                       , leaf 1 3 A₃₉ₗ2220 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2220 9 hyp₃₉ₗ2220 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2219 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2218 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2218 9 hyp₃₉ₗ2218 ≤-refl
                    , leaf 1 3 A₃₉ₗ2217 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2217 9 hyp₃₉ₗ2217 ≤-refl
                    , leaf 1 3 A₃₉ₗ2216 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2216 9 hyp₃₉ₗ2216 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2214 (λ { fzero → refl }) ≤-refl)
                 , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2213 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , leaf 1 3 A₃₉ₗ2211 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2211 9 hyp₃₉ₗ2211 ≤-refl
                       , leaf 1 3 A₃₉ₗ2210 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2210 9 hyp₃₉ₗ2210 ≤-refl
                       , leaf 1 3 A₃₉ₗ2209 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2209 9 hyp₃₉ₗ2209 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2207 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2207 9 hyp₃₉ₗ2207 ≤-refl
                    , leaf 1 3 A₃₉ₗ2206 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2206 9 hyp₃₉ₗ2206 ≤-refl
                    , leaf 1 3 A₃₉ₗ2205 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2205 9 hyp₃₉ₗ2205 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2203 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2203 9 hyp₃₉ₗ2203 ≤-refl
                 , leaf 1 3 A₃₉ₗ2202 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2202 9 hyp₃₉ₗ2202 ≤-refl
                 , leaf 1 3 A₃₉ₗ2201 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2201 9 hyp₃₉ₗ2201 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2199 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2198 (λ { fzero → refl }) ≤-refl)
                 , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2197 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , leaf 1 3 A₃₉ₗ2195 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2195 9 hyp₃₉ₗ2195 ≤-refl
                       , leaf 1 3 A₃₉ₗ2194 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2194 9 hyp₃₉ₗ2194 ≤-refl
                       , leaf 1 3 A₃₉ₗ2193 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2193 9 hyp₃₉ₗ2193 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2192 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2191 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2191 9 hyp₃₉ₗ2191 ≤-refl
                    , leaf 1 3 A₃₉ₗ2190 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2190 9 hyp₃₉ₗ2190 ≤-refl
                    , leaf 1 3 A₃₉ₗ2189 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2189 9 hyp₃₉ₗ2189 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2187 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2187 9 hyp₃₉ₗ2187 ≤-refl
                 , leaf 1 3 A₃₉ₗ2186 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2186 9 hyp₃₉ₗ2186 ≤-refl
                 , leaf 1 3 A₃₉ₗ2185 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2185 9 hyp₃₉ₗ2185 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2183 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2182 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2180 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2180 9 hyp₃₉ₗ2180 ≤-refl
                       , leaf 1 3 A₃₉ₗ2179 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2179 9 hyp₃₉ₗ2179 ≤-refl
                       , leaf 1 3 A₃₉ₗ2178 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2178 9 hyp₃₉ₗ2178 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2176 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2176 9 hyp₃₉ₗ2176 ≤-refl
                    , leaf 1 3 A₃₉ₗ2175 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2175 9 hyp₃₉ₗ2175 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2173 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2173 9 hyp₃₉ₗ2173 ≤-refl
                    , leaf 1 3 A₃₉ₗ2172 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2172 9 hyp₃₉ₗ2172 ≤-refl
                    , leaf 1 3 A₃₉ₗ2171 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2171 9 hyp₃₉ₗ2171 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2169 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2169 9 hyp₃₉ₗ2169 ≤-refl
                 , leaf 1 3 A₃₉ₗ2168 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2168 9 hyp₃₉ₗ2168 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2166 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2166 9 hyp₃₉ₗ2166 ≤-refl
                 , leaf 1 3 A₃₉ₗ2165 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2165 9 hyp₃₉ₗ2165 ≤-refl
                 , leaf 1 3 A₃₉ₗ2164 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2164 9 hyp₃₉ₗ2164 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ2162 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2162 9 hyp₃₉ₗ2162 ≤-refl
              , leaf 1 3 A₃₉ₗ2161 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2161 9 hyp₃₉ₗ2161 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2160 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2159 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2157 (λ { fzero → refl }) ≤-refl)
                 , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2156 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2155 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , leaf 1 3 A₃₉ₗ2154 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2154 9 hyp₃₉ₗ2154 ≤-refl
                       , leaf 1 3 A₃₉ₗ2153 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2153 9 hyp₃₉ₗ2153 ≤-refl
                       , leaf 1 3 A₃₉ₗ2152 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2152 9 hyp₃₉ₗ2152 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2150 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2150 9 hyp₃₉ₗ2150 ≤-refl
                    , leaf 1 3 A₃₉ₗ2149 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2149 9 hyp₃₉ₗ2149 ≤-refl
                    , leaf 1 3 A₃₉ₗ2148 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2148 9 hyp₃₉ₗ2148 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2146 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2146 9 hyp₃₉ₗ2146 ≤-refl
                 , leaf 1 3 A₃₉ₗ2145 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2145 9 hyp₃₉ₗ2145 ≤-refl
                 , leaf 1 3 A₃₉ₗ2144 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2144 9 hyp₃₉ₗ2144 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2142 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2141 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ2139 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2139 9 hyp₃₉ₗ2139 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2138 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2138 9 hyp₃₉ₗ2138 ≤-refl
                       , leaf 1 3 A₃₉ₗ2137 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2137 9 hyp₃₉ₗ2137 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2136 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2135 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2135 9 hyp₃₉ₗ2135 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2133 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2133 9 hyp₃₉ₗ2133 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2132 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2132 9 hyp₃₉ₗ2132 ≤-refl
                    , leaf 1 3 A₃₉ₗ2131 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2131 9 hyp₃₉ₗ2131 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2129 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2129 9 hyp₃₉ₗ2129 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ2127 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2127 9 hyp₃₉ₗ2127 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2126 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2126 9 hyp₃₉ₗ2126 ≤-refl
                 , leaf 1 3 A₃₉ₗ2125 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2125 9 hyp₃₉ₗ2125 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ2123 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2123 9 hyp₃₉ₗ2123 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2121 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2120 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2119 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ2117 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2117 9 hyp₃₉ₗ2117 ≤-refl
                    , leaf 1 3 A₃₉ₗ2116 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2116 9 hyp₃₉ₗ2116 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2115 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2115 9 hyp₃₉ₗ2115 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2112 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2112 9 hyp₃₉ₗ2112 ≤-refl
                 , leaf 1 3 A₃₉ₗ2111 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2111 9 hyp₃₉ₗ2111 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2110 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2110 9 hyp₃₉ₗ2110 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ2107 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2107 9 hyp₃₉ₗ2107 ≤-refl
              , leaf 1 3 A₃₉ₗ2106 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2106 9 hyp₃₉ₗ2106 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2105 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2105 9 hyp₃₉ₗ2105 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2103 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2102 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2101 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2099 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2099 9 hyp₃₉ₗ2099 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2098 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2098 9 hyp₃₉ₗ2098 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (leaf 1 3 A₃₉ₗ2097 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2097 9 hyp₃₉ₗ2097 ≤-refl
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2096 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2095 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2094 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2094 9 hyp₃₉ₗ2094 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2093 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2092 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2091 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2091 9 hyp₃₉ₗ2091 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2090 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2090 9 hyp₃₉ₗ2090 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2089 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2088 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2087 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2087 9 hyp₃₉ₗ2087 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2086 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2085 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2084 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2084 9 hyp₃₉ₗ2084 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2083 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2083 9 hyp₃₉ₗ2083 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2082 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2082 9 hyp₃₉ₗ2082 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2081 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2080 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2079 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2079 9 hyp₃₉ₗ2079 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2078 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2077 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2076 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2076 9 hyp₃₉ₗ2076 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2075 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2075 9 hyp₃₉ₗ2075 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2074 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2073 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2072 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2072 9 hyp₃₉ₗ2072 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2071 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2070 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ2069 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2069 9 hyp₃₉ₗ2069 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2068 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2068 9 hyp₃₉ₗ2068 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2067 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2067 9 hyp₃₉ₗ2067 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2066 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2065 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2064 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2064 9 hyp₃₉ₗ2064 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2063 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2062 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ2061 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2061 9 hyp₃₉ₗ2061 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2060 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2060 9 hyp₃₉ₗ2060 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2059 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2058 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ2057 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2057 9 hyp₃₉ₗ2057 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2056 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2055 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2054 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2053 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2052 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2051 (λ { fzero → refl }) ≤-refl)
                 , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2050 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2049 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , leaf 1 3 A₃₉ₗ2048 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2048 9 hyp₃₉ₗ2048 ≤-refl
                       , leaf 1 3 A₃₉ₗ2047 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2047 9 hyp₃₉ₗ2047 ≤-refl
                       , leaf 1 3 A₃₉ₗ2046 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2046 9 hyp₃₉ₗ2046 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2045 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2044 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2044 9 hyp₃₉ₗ2044 ≤-refl
                    , leaf 1 3 A₃₉ₗ2043 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2043 9 hyp₃₉ₗ2043 ≤-refl
                    , leaf 1 3 A₃₉ₗ2042 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2042 9 hyp₃₉ₗ2042 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2041 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2040 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2040 9 hyp₃₉ₗ2040 ≤-refl
                 , leaf 1 3 A₃₉ₗ2039 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2039 9 hyp₃₉ₗ2039 ≤-refl
                 , leaf 1 3 A₃₉ₗ2038 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2038 9 hyp₃₉ₗ2038 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2037 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2036 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ2035 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2034 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2033 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2033 9 hyp₃₉ₗ2033 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (leaf 1 3 A₃₉ₗ2032 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2032 9 hyp₃₉ₗ2032 ≤-refl
                          , leaf 1 3 A₃₉ₗ2031 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2031 9 hyp₃₉ₗ2031 ≤-refl
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2030 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , leaf 1 3 A₃₉ₗ2029 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2029 9 hyp₃₉ₗ2029 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2028 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2027 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2027 9 hyp₃₉ₗ2027 ≤-refl
                       , leaf 1 3 A₃₉ₗ2026 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2026 9 hyp₃₉ₗ2026 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2025 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2024 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2024 9 hyp₃₉ₗ2024 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2023 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2022 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2022 9 hyp₃₉ₗ2022 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ2021 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2021 9 hyp₃₉ₗ2021 ≤-refl
                       , leaf 1 3 A₃₉ₗ2020 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2020 9 hyp₃₉ₗ2020 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2019 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ2018 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2018 9 hyp₃₉ₗ2018 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2017 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2016 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2016 9 hyp₃₉ₗ2016 ≤-refl
                    , leaf 1 3 A₃₉ₗ2015 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2015 9 hyp₃₉ₗ2015 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2014 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2013 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2013 9 hyp₃₉ₗ2013 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2012 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2011 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2011 9 hyp₃₉ₗ2011 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ2010 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2010 9 hyp₃₉ₗ2010 ≤-refl
                    , leaf 1 3 A₃₉ₗ2009 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2009 9 hyp₃₉ₗ2009 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2008 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ2007 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2007 9 hyp₃₉ₗ2007 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2006 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ2005 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2005 9 hyp₃₉ₗ2005 ≤-refl
                 , leaf 1 3 A₃₉ₗ2004 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2004 9 hyp₃₉ₗ2004 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2003 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ2002 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ2002 9 hyp₃₉ₗ2002 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2001 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ2000 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1999 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1998 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1997 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1996 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1996 9 hyp₃₉ₗ1996 ≤-refl
                    , leaf 1 3 A₃₉ₗ1995 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1995 9 hyp₃₉ₗ1995 ≤-refl
                    , leaf 1 3 A₃₉ₗ1994 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1994 9 hyp₃₉ₗ1994 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1993 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1992 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1992 9 hyp₃₉ₗ1992 ≤-refl
                 , leaf 1 3 A₃₉ₗ1991 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1991 9 hyp₃₉ₗ1991 ≤-refl
                 , leaf 1 3 A₃₉ₗ1990 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1990 9 hyp₃₉ₗ1990 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1989 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1988 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1988 9 hyp₃₉ₗ1988 ≤-refl
              , leaf 1 3 A₃₉ₗ1987 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1987 9 hyp₃₉ₗ1987 ≤-refl
              , leaf 1 3 A₃₉ₗ1986 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1986 9 hyp₃₉ₗ1986 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1985 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1984 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1983 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1982 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1981 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1981 9 hyp₃₉ₗ1981 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1980 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1980 9 hyp₃₉ₗ1980 ≤-refl
                       , leaf 1 3 A₃₉ₗ1979 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1979 9 hyp₃₉ₗ1979 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1978 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1977 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1977 9 hyp₃₉ₗ1977 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1976 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1975 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1975 9 hyp₃₉ₗ1975 ≤-refl
                    , leaf 1 3 A₃₉ₗ1974 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1974 9 hyp₃₉ₗ1974 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1973 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1972 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1972 9 hyp₃₉ₗ1972 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1971 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1970 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1970 9 hyp₃₉ₗ1970 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1969 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1969 9 hyp₃₉ₗ1969 ≤-refl
                    , leaf 1 3 A₃₉ₗ1968 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1968 9 hyp₃₉ₗ1968 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1967 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1966 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1966 9 hyp₃₉ₗ1966 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1965 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1964 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1964 9 hyp₃₉ₗ1964 ≤-refl
                 , leaf 1 3 A₃₉ₗ1963 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1963 9 hyp₃₉ₗ1963 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1962 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1961 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1961 9 hyp₃₉ₗ1961 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1960 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1959 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1959 9 hyp₃₉ₗ1959 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1958 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1958 9 hyp₃₉ₗ1958 ≤-refl
                 , leaf 1 3 A₃₉ₗ1957 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1957 9 hyp₃₉ₗ1957 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1956 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1955 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1955 9 hyp₃₉ₗ1955 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1954 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1953 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1953 9 hyp₃₉ₗ1953 ≤-refl
              , leaf 1 3 A₃₉ₗ1952 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1952 9 hyp₃₉ₗ1952 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1951 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1950 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1950 9 hyp₃₉ₗ1950 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1949 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1948 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1947 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1946 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1945 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1944 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1943 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1943 9 hyp₃₉ₗ1943 ≤-refl
                    , leaf 1 3 A₃₉ₗ1942 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1942 9 hyp₃₉ₗ1942 ≤-refl
                    , leaf 1 3 A₃₉ₗ1941 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1941 9 hyp₃₉ₗ1941 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1940 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1939 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1939 9 hyp₃₉ₗ1939 ≤-refl
                 , leaf 1 3 A₃₉ₗ1938 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1938 9 hyp₃₉ₗ1938 ≤-refl
                 , leaf 1 3 A₃₉ₗ1937 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1937 9 hyp₃₉ₗ1937 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1936 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1935 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1935 9 hyp₃₉ₗ1935 ≤-refl
              , leaf 1 3 A₃₉ₗ1934 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1934 9 hyp₃₉ₗ1934 ≤-refl
              , leaf 1 3 A₃₉ₗ1933 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1933 9 hyp₃₉ₗ1933 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1932 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1931 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1930 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1929 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1928 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1928 9 hyp₃₉ₗ1928 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1927 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1927 9 hyp₃₉ₗ1927 ≤-refl
                       , leaf 1 3 A₃₉ₗ1926 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1926 9 hyp₃₉ₗ1926 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1925 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1924 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1924 9 hyp₃₉ₗ1924 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1923 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1922 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1922 9 hyp₃₉ₗ1922 ≤-refl
                    , leaf 1 3 A₃₉ₗ1921 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1921 9 hyp₃₉ₗ1921 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1920 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1919 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1919 9 hyp₃₉ₗ1919 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1918 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1917 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1917 9 hyp₃₉ₗ1917 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1916 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1916 9 hyp₃₉ₗ1916 ≤-refl
                    , leaf 1 3 A₃₉ₗ1915 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1915 9 hyp₃₉ₗ1915 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1914 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1913 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1913 9 hyp₃₉ₗ1913 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1912 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1911 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1911 9 hyp₃₉ₗ1911 ≤-refl
                 , leaf 1 3 A₃₉ₗ1910 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1910 9 hyp₃₉ₗ1910 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1909 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1908 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1908 9 hyp₃₉ₗ1908 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1907 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1906 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1906 9 hyp₃₉ₗ1906 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1905 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1905 9 hyp₃₉ₗ1905 ≤-refl
                 , leaf 1 3 A₃₉ₗ1904 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1904 9 hyp₃₉ₗ1904 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1903 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1902 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1902 9 hyp₃₉ₗ1902 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1901 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1900 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1900 9 hyp₃₉ₗ1900 ≤-refl
              , leaf 1 3 A₃₉ₗ1899 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1899 9 hyp₃₉ₗ1899 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1898 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1897 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1897 9 hyp₃₉ₗ1897 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1896 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1895 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1894 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1893 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1892 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ1891 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1891 9 hyp₃₉ₗ1891 ≤-refl
                 , leaf 1 3 A₃₉ₗ1890 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1890 9 hyp₃₉ₗ1890 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1889 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1889 9 hyp₃₉ₗ1889 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1888 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1887 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1886 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1886 9 hyp₃₉ₗ1886 ≤-refl
              , leaf 1 3 A₃₉ₗ1885 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1885 9 hyp₃₉ₗ1885 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1884 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1884 9 hyp₃₉ₗ1884 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1883 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1882 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1881 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1881 9 hyp₃₉ₗ1881 ≤-refl
           , leaf 1 3 A₃₉ₗ1880 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1880 9 hyp₃₉ₗ1880 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1879 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1879 9 hyp₃₉ₗ1879 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1878 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1877 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1876 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1875 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1874 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1873 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1873 9 hyp₃₉ₗ1873 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1872 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1872 9 hyp₃₉ₗ1872 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1871 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1871 9 hyp₃₉ₗ1871 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1870 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1869 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1868 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1868 9 hyp₃₉ₗ1868 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1867 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1866 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1865 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1865 9 hyp₃₉ₗ1865 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1864 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1864 9 hyp₃₉ₗ1864 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1863 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1862 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1861 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1861 9 hyp₃₉ₗ1861 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1860 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1859 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1858 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1858 9 hyp₃₉ₗ1858 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1857 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1857 9 hyp₃₉ₗ1857 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1856 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1856 9 hyp₃₉ₗ1856 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1855 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1854 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1853 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1853 9 hyp₃₉ₗ1853 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1852 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1851 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1850 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1850 9 hyp₃₉ₗ1850 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1849 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1849 9 hyp₃₉ₗ1849 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1848 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1847 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1846 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1846 9 hyp₃₉ₗ1846 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1845 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1844 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1843 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1843 9 hyp₃₉ₗ1843 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1842 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1842 9 hyp₃₉ₗ1842 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1841 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1841 9 hyp₃₉ₗ1841 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1840 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1839 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1838 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1838 9 hyp₃₉ₗ1838 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1837 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1836 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1835 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1835 9 hyp₃₉ₗ1835 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1834 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1834 9 hyp₃₉ₗ1834 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1833 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1832 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1831 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1831 9 hyp₃₉ₗ1831 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1830 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1829 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₃₉ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₉ₗ1828 10 hyp₃₉ₚ10 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1827 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1826 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1825 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1824 (λ { fzero → refl }) ≤-refl)
                 , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1823 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1822 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , leaf 1 3 A₃₉ₗ1821 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1821 9 hyp₃₉ₗ1821 ≤-refl
                       , leaf 1 3 A₃₉ₗ1820 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1820 9 hyp₃₉ₗ1820 ≤-refl
                       , leaf 1 3 A₃₉ₗ1819 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1819 9 hyp₃₉ₗ1819 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1818 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1817 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1817 9 hyp₃₉ₗ1817 ≤-refl
                    , leaf 1 3 A₃₉ₗ1816 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1816 9 hyp₃₉ₗ1816 ≤-refl
                    , leaf 1 3 A₃₉ₗ1815 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1815 9 hyp₃₉ₗ1815 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1814 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1813 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1813 9 hyp₃₉ₗ1813 ≤-refl
                 , leaf 1 3 A₃₉ₗ1812 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1812 9 hyp₃₉ₗ1812 ≤-refl
                 , leaf 1 3 A₃₉ₗ1811 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1811 9 hyp₃₉ₗ1811 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1810 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1809 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1808 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1807 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1806 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1806 9 hyp₃₉ₗ1806 ≤-refl
                    , leaf 1 3 A₃₉ₗ1805 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1805 9 hyp₃₉ₗ1805 ≤-refl
                    , leaf 1 3 A₃₉ₗ1804 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1804 9 hyp₃₉ₗ1804 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1803 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1802 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1802 9 hyp₃₉ₗ1802 ≤-refl
                 , leaf 1 3 A₃₉ₗ1801 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1801 9 hyp₃₉ₗ1801 ≤-refl
                 , leaf 1 3 A₃₉ₗ1800 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1800 9 hyp₃₉ₗ1800 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1799 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1798 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1798 9 hyp₃₉ₗ1798 ≤-refl
              , leaf 1 3 A₃₉ₗ1797 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1797 9 hyp₃₉ₗ1797 ≤-refl
              , leaf 1 3 A₃₉ₗ1796 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1796 9 hyp₃₉ₗ1796 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1795 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1794 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1793 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1792 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1791 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1790 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1790 9 hyp₃₉ₗ1790 ≤-refl
                    , leaf 1 3 A₃₉ₗ1789 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1789 9 hyp₃₉ₗ1789 ≤-refl
                    , leaf 1 3 A₃₉ₗ1788 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1788 9 hyp₃₉ₗ1788 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1787 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1786 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1786 9 hyp₃₉ₗ1786 ≤-refl
                 , leaf 1 3 A₃₉ₗ1785 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1785 9 hyp₃₉ₗ1785 ≤-refl
                 , leaf 1 3 A₃₉ₗ1784 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1784 9 hyp₃₉ₗ1784 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1783 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1782 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1782 9 hyp₃₉ₗ1782 ≤-refl
              , leaf 1 3 A₃₉ₗ1781 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1781 9 hyp₃₉ₗ1781 ≤-refl
              , leaf 1 3 A₃₉ₗ1780 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1780 9 hyp₃₉ₗ1780 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1779 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1778 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1777 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1776 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1775 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1775 9 hyp₃₉ₗ1775 ≤-refl
                    , leaf 1 3 A₃₉ₗ1774 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1774 9 hyp₃₉ₗ1774 ≤-refl
                    , leaf 1 3 A₃₉ₗ1773 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1773 9 hyp₃₉ₗ1773 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1772 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1771 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1771 9 hyp₃₉ₗ1771 ≤-refl
                 , leaf 1 3 A₃₉ₗ1770 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1770 9 hyp₃₉ₗ1770 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1769 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1768 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1768 9 hyp₃₉ₗ1768 ≤-refl
                 , leaf 1 3 A₃₉ₗ1767 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1767 9 hyp₃₉ₗ1767 ≤-refl
                 , leaf 1 3 A₃₉ₗ1766 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1766 9 hyp₃₉ₗ1766 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1765 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1764 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1764 9 hyp₃₉ₗ1764 ≤-refl
              , leaf 1 3 A₃₉ₗ1763 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1763 9 hyp₃₉ₗ1763 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1762 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1761 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1761 9 hyp₃₉ₗ1761 ≤-refl
              , leaf 1 3 A₃₉ₗ1760 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1760 9 hyp₃₉ₗ1760 ≤-refl
              , leaf 1 3 A₃₉ₗ1759 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1759 9 hyp₃₉ₗ1759 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1758 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1757 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1757 9 hyp₃₉ₗ1757 ≤-refl
           , leaf 1 3 A₃₉ₗ1756 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1756 9 hyp₃₉ₗ1756 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1755 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1754 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1753 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1752 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1751 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1750 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1749 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1749 9 hyp₃₉ₗ1749 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1748 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1748 9 hyp₃₉ₗ1748 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (leaf 1 3 A₃₉ₗ1747 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1747 9 hyp₃₉ₗ1747 ≤-refl
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1746 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1745 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1744 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1744 9 hyp₃₉ₗ1744 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1743 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1742 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1741 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1741 9 hyp₃₉ₗ1741 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1740 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1740 9 hyp₃₉ₗ1740 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1739 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1739 9 hyp₃₉ₗ1739 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1738 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1737 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1736 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1736 9 hyp₃₉ₗ1736 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1735 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1733 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1733 9 hyp₃₉ₗ1733 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1732 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1732 9 hyp₃₉ₗ1732 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1731 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1731 9 hyp₃₉ₗ1731 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1730 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1729 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1728 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1728 9 hyp₃₉ₗ1728 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1727 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1726 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1725 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1724 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1723 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ1722 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1722 9 hyp₃₉ₗ1722 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1721 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1721 9 hyp₃₉ₗ1721 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1720 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1720 9 hyp₃₉ₗ1720 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1719 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1718 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1717 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1717 9 hyp₃₉ₗ1717 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1716 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1715 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1714 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1714 9 hyp₃₉ₗ1714 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1713 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1713 9 hyp₃₉ₗ1713 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1712 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1712 9 hyp₃₉ₗ1712 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1710 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1709 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1709 9 hyp₃₉ₗ1709 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1708 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1707 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1706 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1706 9 hyp₃₉ₗ1706 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1705 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1705 9 hyp₃₉ₗ1705 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1704 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1704 9 hyp₃₉ₗ1704 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1702 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1701 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1701 9 hyp₃₉ₗ1701 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1700 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1699 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1698 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1697 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1696 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ1694 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1694 9 hyp₃₉ₗ1694 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1693 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1693 9 hyp₃₉ₗ1693 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1692 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1692 9 hyp₃₉ₗ1692 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1690 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1689 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1689 9 hyp₃₉ₗ1689 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1688 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1687 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1686 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1686 9 hyp₃₉ₗ1686 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1685 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1685 9 hyp₃₉ₗ1685 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1684 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1684 9 hyp₃₉ₗ1684 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1683 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1682 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1681 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1681 9 hyp₃₉ₗ1681 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1680 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1679 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1678 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1678 9 hyp₃₉ₗ1678 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1677 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1677 9 hyp₃₉ₗ1677 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1676 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1676 9 hyp₃₉ₗ1676 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1675 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1674 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1673 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1673 9 hyp₃₉ₗ1673 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1672 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1671 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1670 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1669 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1668 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1667 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1667 9 hyp₃₉ₗ1667 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1666 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1666 9 hyp₃₉ₗ1666 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1665 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1665 9 hyp₃₉ₗ1665 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1664 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1663 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1662 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1662 9 hyp₃₉ₗ1662 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1660 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1659 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1659 9 hyp₃₉ₗ1659 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1658 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1658 9 hyp₃₉ₗ1658 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1657 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1656 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1655 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1655 9 hyp₃₉ₗ1655 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1652 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1652 9 hyp₃₉ₗ1652 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1651 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1651 9 hyp₃₉ₗ1651 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1650 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1650 9 hyp₃₉ₗ1650 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1649 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1647 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1647 9 hyp₃₉ₗ1647 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1645 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1644 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1644 9 hyp₃₉ₗ1644 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1643 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1643 9 hyp₃₉ₗ1643 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1642 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1641 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1640 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1640 9 hyp₃₉ₗ1640 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1639 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1638 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1637 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1637 9 hyp₃₉ₗ1637 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1636 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1636 9 hyp₃₉ₗ1636 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1635 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1635 9 hyp₃₉ₗ1635 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1632 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1632 9 hyp₃₉ₗ1632 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1631 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1630 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1629 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1629 9 hyp₃₉ₗ1629 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1628 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1628 9 hyp₃₉ₗ1628 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1627 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1626 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1625 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1625 9 hyp₃₉ₗ1625 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1624 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1622 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1621 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1620 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1619 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1618 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1617 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ1616 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1616 9 hyp₃₉ₗ1616 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1615 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1615 9 hyp₃₉ₗ1615 ≤-refl
                       , leaf 1 3 A₃₉ₗ1614 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1614 9 hyp₃₉ₗ1614 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1613 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1612 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1612 9 hyp₃₉ₗ1612 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1610 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1610 9 hyp₃₉ₗ1610 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1609 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1609 9 hyp₃₉ₗ1609 ≤-refl
                    , leaf 1 3 A₃₉ₗ1608 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1608 9 hyp₃₉ₗ1608 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1607 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1606 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1606 9 hyp₃₉ₗ1606 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1605 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1604 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1604 9 hyp₃₉ₗ1604 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1603 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1603 9 hyp₃₉ₗ1603 ≤-refl
                 , leaf 1 3 A₃₉ₗ1602 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1602 9 hyp₃₉ₗ1602 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1600 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1600 9 hyp₃₉ₗ1600 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1599 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1598 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1597 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1596 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1595 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1595 9 hyp₃₉ₗ1595 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1594 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1594 9 hyp₃₉ₗ1594 ≤-refl
                       , leaf 1 3 A₃₉ₗ1593 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1593 9 hyp₃₉ₗ1593 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , leaf 1 3 A₃₉ₗ1591 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1591 9 hyp₃₉ₗ1591 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1590 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1589 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1589 9 hyp₃₉ₗ1589 ≤-refl
                    , leaf 1 3 A₃₉ₗ1588 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1588 9 hyp₃₉ₗ1588 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1586 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1586 9 hyp₃₉ₗ1586 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1585 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1584 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1584 9 hyp₃₉ₗ1584 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1583 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1583 9 hyp₃₉ₗ1583 ≤-refl
                    , leaf 1 3 A₃₉ₗ1582 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1582 9 hyp₃₉ₗ1582 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1580 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1580 9 hyp₃₉ₗ1580 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1578 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1578 9 hyp₃₉ₗ1578 ≤-refl
                 , leaf 1 3 A₃₉ₗ1577 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1577 9 hyp₃₉ₗ1577 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1576 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1575 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1575 9 hyp₃₉ₗ1575 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1573 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1573 9 hyp₃₉ₗ1573 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1572 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1572 9 hyp₃₉ₗ1572 ≤-refl
                 , leaf 1 3 A₃₉ₗ1571 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1571 9 hyp₃₉ₗ1571 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1570 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1569 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1569 9 hyp₃₉ₗ1569 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1568 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1567 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1567 9 hyp₃₉ₗ1567 ≤-refl
              , leaf 1 3 A₃₉ₗ1566 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1566 9 hyp₃₉ₗ1566 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1565 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1564 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1564 9 hyp₃₉ₗ1564 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1563 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1562 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1561 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1560 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ1558 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1558 9 hyp₃₉ₗ1558 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1557 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1557 9 hyp₃₉ₗ1557 ≤-refl
                    , leaf 1 3 A₃₉ₗ1556 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1556 9 hyp₃₉ₗ1556 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1554 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1554 9 hyp₃₉ₗ1554 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1553 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1552 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1552 9 hyp₃₉ₗ1552 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1551 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1551 9 hyp₃₉ₗ1551 ≤-refl
                 , leaf 1 3 A₃₉ₗ1550 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1550 9 hyp₃₉ₗ1550 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1548 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1548 9 hyp₃₉ₗ1548 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1546 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1546 9 hyp₃₉ₗ1546 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1545 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1545 9 hyp₃₉ₗ1545 ≤-refl
              , leaf 1 3 A₃₉ₗ1544 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1544 9 hyp₃₉ₗ1544 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1543 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1542 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1542 9 hyp₃₉ₗ1542 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1540 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1539 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1537 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1537 9 hyp₃₉ₗ1537 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1536 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1536 9 hyp₃₉ₗ1536 ≤-refl
                    , leaf 1 3 A₃₉ₗ1535 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1535 9 hyp₃₉ₗ1535 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1534 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ1533 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1533 9 hyp₃₉ₗ1533 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1531 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1531 9 hyp₃₉ₗ1531 ≤-refl
                 , leaf 1 3 A₃₉ₗ1530 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1530 9 hyp₃₉ₗ1530 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1528 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1528 9 hyp₃₉ₗ1528 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1526 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1526 9 hyp₃₉ₗ1526 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1525 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1525 9 hyp₃₉ₗ1525 ≤-refl
                 , leaf 1 3 A₃₉ₗ1524 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1524 9 hyp₃₉ₗ1524 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1522 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1522 9 hyp₃₉ₗ1522 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1520 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1520 9 hyp₃₉ₗ1520 ≤-refl
              , leaf 1 3 A₃₉ₗ1519 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1519 9 hyp₃₉ₗ1519 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1517 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1517 9 hyp₃₉ₗ1517 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1515 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1515 9 hyp₃₉ₗ1515 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1514 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1514 9 hyp₃₉ₗ1514 ≤-refl
              , leaf 1 3 A₃₉ₗ1513 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1513 9 hyp₃₉ₗ1513 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1512 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1511 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1511 9 hyp₃₉ₗ1511 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1509 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1509 9 hyp₃₉ₗ1509 ≤-refl
           , leaf 1 3 A₃₉ₗ1508 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1508 9 hyp₃₉ₗ1508 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1507 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₉ₗ1506 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1506 9 hyp₃₉ₗ1506 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1504 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1503 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1502 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1501 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ1499 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1499 9 hyp₃₉ₗ1499 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1498 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1498 9 hyp₃₉ₗ1498 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1497 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1497 9 hyp₃₉ₗ1497 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1495 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1494 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1494 9 hyp₃₉ₗ1494 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1492 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ1491 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1491 9 hyp₃₉ₗ1491 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1490 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1490 9 hyp₃₉ₗ1490 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1489 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1489 9 hyp₃₉ₗ1489 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1486 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1486 9 hyp₃₉ₗ1486 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1485 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1484 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1483 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1483 9 hyp₃₉ₗ1483 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1482 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1482 9 hyp₃₉ₗ1482 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1481 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1481 9 hyp₃₉ₗ1481 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1478 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1478 9 hyp₃₉ₗ1478 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1475 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1474 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1472 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1472 9 hyp₃₉ₗ1472 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₃₉ₗ1471 (M₃₉ₗ1471) (M₃₉ₗ1471-inj) orth₃₉ₗ1471 6 hyp₃₉ₗ1471 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1470 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1470 9 hyp₃₉ₗ1470 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1467 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1467 9 hyp₃₉ₗ1467 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1465 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 6 A₃₉ₗ1464 (M₃₉ₗ1464) (M₃₉ₗ1464-inj) orth₃₉ₗ1464 6 hyp₃₉ₗ1464 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1463 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1463 9 hyp₃₉ₗ1463 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1462 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1460 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1460 9 hyp₃₉ₗ1460 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1457 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1457 9 hyp₃₉ₗ1457 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1455 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1455 9 hyp₃₉ₗ1455 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1454 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1453 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1452 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1452 9 hyp₃₉ₗ1452 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1451 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1449 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1449 9 hyp₃₉ₗ1449 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1446 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1445 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1445 9 hyp₃₉ₗ1445 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1444 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1443 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1442 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1442 9 hyp₃₉ₗ1442 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1439 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1439 9 hyp₃₉ₗ1439 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1438 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1437 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1436 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1436 9 hyp₃₉ₗ1436 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1435 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1434 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1434 9 hyp₃₉ₗ1434 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1433 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1432 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1431 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1431 9 hyp₃₉ₗ1431 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1430 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1428 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1428 9 hyp₃₉ₗ1428 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1425 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1424 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1424 9 hyp₃₉ₗ1424 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1423 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1421 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1421 9 hyp₃₉ₗ1421 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1419 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1418 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1418 9 hyp₃₉ₗ1418 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1417 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ1415 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1414 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1413 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1412 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , leaf 1 3 A₃₉ₗ1411 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1411 9 hyp₃₉ₗ1411 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1410 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1410 9 hyp₃₉ₗ1410 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1409 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1409 9 hyp₃₉ₗ1409 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1408 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1406 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1406 9 hyp₃₉ₗ1406 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1405 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1404 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ1403 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1403 9 hyp₃₉ₗ1403 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1402 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1402 9 hyp₃₉ₗ1402 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1401 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1401 9 hyp₃₉ₗ1401 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1400 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1398 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1398 9 hyp₃₉ₗ1398 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1397 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₉ₗ1395 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1395 9 hyp₃₉ₗ1395 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1394 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1394 9 hyp₃₉ₗ1394 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1393 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1393 9 hyp₃₉ₗ1393 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1392 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1390 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1390 9 hyp₃₉ₗ1390 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1389 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1388 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1387 (λ { fzero → refl }) ≤-refl)
     , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ1386 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1384 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1384 9 hyp₃₉ₗ1384 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ1382 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1382 9 hyp₃₉ₗ1382 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1381 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1379 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1379 9 hyp₃₉ₗ1379 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1377 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1376 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1376 9 hyp₃₉ₗ1376 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1375 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1372 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1372 9 hyp₃₉ₗ1372 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1369 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1369 9 hyp₃₉ₗ1369 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1366 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1366 9 hyp₃₉ₗ1366 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1363 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1363 9 hyp₃₉ₗ1363 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1362 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ1361 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1361 9 hyp₃₉ₗ1361 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1360 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1359 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1358 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1358 9 hyp₃₉ₗ1358 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1357 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1356 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1355 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1355 9 hyp₃₉ₗ1355 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1354 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1353 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1351 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1351 9 hyp₃₉ₗ1351 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1349 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1348 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1348 9 hyp₃₉ₗ1348 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1347 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1346 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1345 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1345 9 hyp₃₉ₗ1345 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ1342 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1342 9 hyp₃₉ₗ1342 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ1340 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1340 9 hyp₃₉ₗ1340 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1338 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1337 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1337 9 hyp₃₉ₗ1337 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1336 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1334 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1334 9 hyp₃₉ₗ1334 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1331 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ1330 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1330 9 hyp₃₉ₗ1330 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ1327 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1327 9 hyp₃₉ₗ1327 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ1324 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ1324 9 hyp₃₉ₗ1324 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

