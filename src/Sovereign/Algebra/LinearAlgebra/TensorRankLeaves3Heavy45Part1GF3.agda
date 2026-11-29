{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45Part1GF3
-- M55 重条目分册 45 的树的第 1 部分（507 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy45DataGF3; 主模块 TensorRankLeaves3Heavy45GF3 把各部分接回去并给出 V₄₅-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45Part1GF3 where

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
-- 树的第 1 部分: 507 片叶子, 1 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (11), 507 片叶子
--   叶 950: 路径 (11, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ950 : Fin 3 → Fin 1
s₄₅ₗ950 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 951: 路径 (11, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ951 : Fin 3 → Fin 1
s₄₅ₗ951 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 952: 路径 (11, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ952 : Fin 3 → Fin 1
s₄₅ₗ952 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 953: 路径 (11, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ953 : Fin 3 → Fin 1
s₄₅ₗ953 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 954: 路径 (11, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ954 : Fin 1 → Fin 1
s₄₅ₗ954 = (λ { fzero → fzero })

--   叶 955: 路径 (11, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ955 : Fin 1 → Fin 1
s₄₅ₗ955 = (λ { fzero → fzero })

--   叶 956: 路径 (11, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ956 : Fin 3 → Fin 1
s₄₅ₗ956 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 957: 路径 (11, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ957 : Fin 3 → Fin 1
s₄₅ₗ957 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 958: 路径 (11, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ958 : Fin 3 → Fin 1
s₄₅ₗ958 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 959: 路径 (11, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ959 : Fin 3 → Fin 1
s₄₅ₗ959 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 960: 路径 (11, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ960 : Fin 1 → Fin 1
s₄₅ₗ960 = (λ { fzero → fzero })

--   叶 961: 路径 (11, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ961 : Fin 1 → Fin 1
s₄₅ₗ961 = (λ { fzero → fzero })

--   叶 962: 路径 (11, 4, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ962 : Fin 1 → Fin 3 → Trit
A₄₅ₗ962 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ962 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ962 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ962 fzero fzero = refl
orth₄₅ₗ962 fzero (fsuc fzero) = refl
orth₄₅ₗ962 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ962 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ962 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ962 = line-bound≡ B₄₅ A₄₅ₗ962 9 refl

--   叶 963: 路径 (11, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ963 : Fin 3 → Fin 1
s₄₅ₗ963 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 964: 路径 (11, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ964 : Fin 3 → Fin 1
s₄₅ₗ964 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 965: 路径 (11, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ965 : Fin 3 → Fin 1
s₄₅ₗ965 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 966: 路径 (11, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ966 : Fin 3 → Fin 1
s₄₅ₗ966 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 967: 路径 (11, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ967 : Fin 1 → Fin 1
s₄₅ₗ967 = (λ { fzero → fzero })

--   叶 968: 路径 (11, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ968 : Fin 1 → Fin 1
s₄₅ₗ968 = (λ { fzero → fzero })

--   叶 969: 路径 (11, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ969 : Fin 3 → Fin 1
s₄₅ₗ969 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 970: 路径 (11, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ970 : Fin 3 → Fin 1
s₄₅ₗ970 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 971: 路径 (11, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ971 : Fin 3 → Fin 1
s₄₅ₗ971 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 972: 路径 (11, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ972 : Fin 3 → Fin 1
s₄₅ₗ972 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 973: 路径 (11, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ973 : Fin 1 → Fin 1
s₄₅ₗ973 = (λ { fzero → fzero })

--   叶 974: 路径 (11, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ974 : Fin 1 → Fin 1
s₄₅ₗ974 = (λ { fzero → fzero })

--   叶 975: 路径 (11, 5, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ975 : Fin 1 → Fin 3 → Trit
A₄₅ₗ975 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ975 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ975 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ975 fzero fzero = refl
orth₄₅ₗ975 fzero (fsuc fzero) = refl
orth₄₅ₗ975 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ975 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ975 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ975 = line-bound≡ B₄₅ A₄₅ₗ975 9 refl

--   叶 976: 路径 (11, 5, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ976 : Fin 3 → Fin 1
s₄₅ₗ976 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 977: 路径 (11, 5, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ977 : Fin 3 → Fin 1
s₄₅ₗ977 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 978: 路径 (11, 5, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ978 : Fin 3 → Fin 1
s₄₅ₗ978 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 979: 路径 (11, 5, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ979 : Fin 3 → Fin 1
s₄₅ₗ979 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 980: 路径 (11, 5, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ980 : Fin 1 → Fin 1
s₄₅ₗ980 = (λ { fzero → fzero })

--   叶 981: 路径 (11, 5, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ981 : Fin 1 → Fin 1
s₄₅ₗ981 = (λ { fzero → fzero })

--   叶 982: 路径 (11, 5, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ982 : Fin 3 → Fin 1
s₄₅ₗ982 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 983: 路径 (11, 5, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ983 : Fin 3 → Fin 1
s₄₅ₗ983 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 984: 路径 (11, 5, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ984 : Fin 3 → Fin 1
s₄₅ₗ984 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 985: 路径 (11, 5, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ985 : Fin 3 → Fin 1
s₄₅ₗ985 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 986: 路径 (11, 5, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ986 : Fin 1 → Fin 1
s₄₅ₗ986 = (λ { fzero → fzero })

--   叶 987: 路径 (11, 5, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ987 : Fin 1 → Fin 1
s₄₅ₗ987 = (λ { fzero → fzero })

--   叶 988: 路径 (11, 5, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ988 : Fin 1 → Fin 3 → Trit
A₄₅ₗ988 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ988 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ988 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ988 fzero fzero = refl
orth₄₅ₗ988 fzero (fsuc fzero) = refl
orth₄₅ₗ988 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ988 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ988 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ988 = line-bound≡ B₄₅ A₄₅ₗ988 9 refl

--   叶 989: 路径 (11, 5, 5, 5), 选格 [1, 2, 3], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ989 : Fin 3 → Fin 1
s₄₅ₗ989 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 990: 路径 (11, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ990 : Fin 3 → Fin 1
s₄₅ₗ990 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 991: 路径 (11, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ991 : Fin 3 → Fin 1
s₄₅ₗ991 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 992: 路径 (11, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ992 : Fin 3 → Fin 1
s₄₅ₗ992 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 993: 路径 (11, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ993 : Fin 3 → Fin 1
s₄₅ₗ993 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 994: 路径 (11, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ994 : Fin 1 → Fin 1
s₄₅ₗ994 = (λ { fzero → fzero })

--   叶 995: 路径 (11, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ995 : Fin 1 → Fin 1
s₄₅ₗ995 = (λ { fzero → fzero })

--   叶 996: 路径 (11, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ996 : Fin 3 → Fin 1
s₄₅ₗ996 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 997: 路径 (11, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ997 : Fin 3 → Fin 1
s₄₅ₗ997 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 998: 路径 (11, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ998 : Fin 3 → Fin 1
s₄₅ₗ998 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 999: 路径 (11, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ999 : Fin 3 → Fin 1
s₄₅ₗ999 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1000: 路径 (11, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1000 : Fin 1 → Fin 1
s₄₅ₗ1000 = (λ { fzero → fzero })

--   叶 1001: 路径 (11, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1001 : Fin 1 → Fin 1
s₄₅ₗ1001 = (λ { fzero → fzero })

--   叶 1002: 路径 (11, 6, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1002 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1002 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1002 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1002 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1002 fzero fzero = refl
orth₄₅ₗ1002 fzero (fsuc fzero) = refl
orth₄₅ₗ1002 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1002 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1002 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1002 = line-bound≡ B₄₅ A₄₅ₗ1002 9 refl

--   叶 1003: 路径 (11, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1003 : Fin 3 → Fin 1
s₄₅ₗ1003 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1004: 路径 (11, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1004 : Fin 3 → Fin 1
s₄₅ₗ1004 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1005: 路径 (11, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1005 : Fin 3 → Fin 1
s₄₅ₗ1005 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1006: 路径 (11, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1006 : Fin 3 → Fin 1
s₄₅ₗ1006 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1007: 路径 (11, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1007 : Fin 1 → Fin 1
s₄₅ₗ1007 = (λ { fzero → fzero })

--   叶 1008: 路径 (11, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1008 : Fin 1 → Fin 1
s₄₅ₗ1008 = (λ { fzero → fzero })

--   叶 1009: 路径 (11, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1009 : Fin 3 → Fin 1
s₄₅ₗ1009 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1010: 路径 (11, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1010 : Fin 3 → Fin 1
s₄₅ₗ1010 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1011: 路径 (11, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1011 : Fin 3 → Fin 1
s₄₅ₗ1011 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1012: 路径 (11, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1012 : Fin 3 → Fin 1
s₄₅ₗ1012 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1013: 路径 (11, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1013 : Fin 1 → Fin 1
s₄₅ₗ1013 = (λ { fzero → fzero })

--   叶 1014: 路径 (11, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1014 : Fin 1 → Fin 1
s₄₅ₗ1014 = (λ { fzero → fzero })

--   叶 1015: 路径 (11, 6, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1015 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1015 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1015 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1015 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1015 fzero fzero = refl
orth₄₅ₗ1015 fzero (fsuc fzero) = refl
orth₄₅ₗ1015 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1015 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1015 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1015 = line-bound≡ B₄₅ A₄₅ₗ1015 9 refl

--   叶 1016: 路径 (11, 6, 5, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1016 : Fin 3 → Fin 1
s₄₅ₗ1016 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1017: 路径 (11, 6, 5, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1017 : Fin 3 → Fin 1
s₄₅ₗ1017 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1018: 路径 (11, 6, 5, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1018 : Fin 3 → Fin 1
s₄₅ₗ1018 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1019: 路径 (11, 6, 5, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1019 : Fin 3 → Fin 1
s₄₅ₗ1019 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1020: 路径 (11, 6, 5, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1020 : Fin 1 → Fin 1
s₄₅ₗ1020 = (λ { fzero → fzero })

--   叶 1021: 路径 (11, 6, 5, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1021 : Fin 1 → Fin 1
s₄₅ₗ1021 = (λ { fzero → fzero })

--   叶 1022: 路径 (11, 6, 5, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1022 : Fin 3 → Fin 1
s₄₅ₗ1022 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1023: 路径 (11, 6, 5, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1023 : Fin 3 → Fin 1
s₄₅ₗ1023 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1024: 路径 (11, 6, 5, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1024 : Fin 3 → Fin 1
s₄₅ₗ1024 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1025: 路径 (11, 6, 5, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1025 : Fin 3 → Fin 1
s₄₅ₗ1025 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1026: 路径 (11, 6, 5, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1026 : Fin 1 → Fin 1
s₄₅ₗ1026 = (λ { fzero → fzero })

--   叶 1027: 路径 (11, 6, 5, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1027 : Fin 1 → Fin 1
s₄₅ₗ1027 = (λ { fzero → fzero })

--   叶 1028: 路径 (11, 6, 5, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1028 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1028 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1028 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1028 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1028 fzero fzero = refl
orth₄₅ₗ1028 fzero (fsuc fzero) = refl
orth₄₅ₗ1028 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1028 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1028 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1028 = line-bound≡ B₄₅ A₄₅ₗ1028 9 refl

--   叶 1029: 路径 (11, 6, 5, 5, 5), 选格 [2, 3, 4], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1029 : Fin 3 → Fin 1
s₄₅ₗ1029 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1030: 路径 (11, 6, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1030 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1030 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1030 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1030 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1030 fzero fzero = refl
orth₄₅ₗ1030 fzero (fsuc fzero) = refl
orth₄₅ₗ1030 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1030 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1030 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1030 = line-bound≡ B₄₅ A₄₅ₗ1030 9 refl

--   叶 1031: 路径 (11, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1031 : Fin 3 → Fin 1
s₄₅ₗ1031 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1032: 路径 (11, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1032 : Fin 3 → Fin 1
s₄₅ₗ1032 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1033: 路径 (11, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1033 : Fin 3 → Fin 1
s₄₅ₗ1033 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1034: 路径 (11, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1034 : Fin 3 → Fin 1
s₄₅ₗ1034 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1035: 路径 (11, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1035 : Fin 1 → Fin 1
s₄₅ₗ1035 = (λ { fzero → fzero })

--   叶 1036: 路径 (11, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1036 : Fin 1 → Fin 1
s₄₅ₗ1036 = (λ { fzero → fzero })

--   叶 1037: 路径 (11, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1037 : Fin 3 → Fin 1
s₄₅ₗ1037 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1038: 路径 (11, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1038 : Fin 3 → Fin 1
s₄₅ₗ1038 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1039: 路径 (11, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1039 : Fin 3 → Fin 1
s₄₅ₗ1039 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1040: 路径 (11, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1040 : Fin 3 → Fin 1
s₄₅ₗ1040 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1041: 路径 (11, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1041 : Fin 1 → Fin 1
s₄₅ₗ1041 = (λ { fzero → fzero })

--   叶 1042: 路径 (11, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1042 : Fin 1 → Fin 1
s₄₅ₗ1042 = (λ { fzero → fzero })

--   叶 1043: 路径 (11, 7, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1043 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1043 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1043 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1043 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1043 fzero fzero = refl
orth₄₅ₗ1043 fzero (fsuc fzero) = refl
orth₄₅ₗ1043 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1043 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1043 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1043 = line-bound≡ B₄₅ A₄₅ₗ1043 9 refl

--   叶 1044: 路径 (11, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1044 : Fin 3 → Fin 1
s₄₅ₗ1044 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1045: 路径 (11, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1045 : Fin 3 → Fin 1
s₄₅ₗ1045 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1046: 路径 (11, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1046 : Fin 3 → Fin 1
s₄₅ₗ1046 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1047: 路径 (11, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1047 : Fin 3 → Fin 1
s₄₅ₗ1047 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1048: 路径 (11, 7, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1048 : Fin 1 → Fin 1
s₄₅ₗ1048 = (λ { fzero → fzero })

--   叶 1049: 路径 (11, 7, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1049 : Fin 1 → Fin 1
s₄₅ₗ1049 = (λ { fzero → fzero })

--   叶 1050: 路径 (11, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1050 : Fin 3 → Fin 1
s₄₅ₗ1050 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1051: 路径 (11, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1051 : Fin 3 → Fin 1
s₄₅ₗ1051 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1052: 路径 (11, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1052 : Fin 3 → Fin 1
s₄₅ₗ1052 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1053: 路径 (11, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1053 : Fin 3 → Fin 1
s₄₅ₗ1053 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1054: 路径 (11, 7, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1054 : Fin 1 → Fin 1
s₄₅ₗ1054 = (λ { fzero → fzero })

--   叶 1055: 路径 (11, 7, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1055 : Fin 1 → Fin 1
s₄₅ₗ1055 = (λ { fzero → fzero })

--   叶 1056: 路径 (11, 7, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1056 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1056 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1056 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1056 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1056 fzero fzero = refl
orth₄₅ₗ1056 fzero (fsuc fzero) = refl
orth₄₅ₗ1056 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1056 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1056 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1056 = line-bound≡ B₄₅ A₄₅ₗ1056 9 refl

--   叶 1057: 路径 (11, 7, 5, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1057 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1057 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1057 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1057 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1057 fzero fzero = refl
orth₄₅ₗ1057 fzero (fsuc fzero) = refl
orth₄₅ₗ1057 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1057 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1057 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1057 = line-bound≡ B₄₅ A₄₅ₗ1057 9 refl

--   叶 1058: 路径 (11, 7, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1058 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1058 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1058 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1058 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1058 fzero fzero = refl
orth₄₅ₗ1058 fzero (fsuc fzero) = refl
orth₄₅ₗ1058 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1058 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1058 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1058 = line-bound≡ B₄₅ A₄₅ₗ1058 9 refl

--   叶 1059: 路径 (11, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1059 : Fin 2 → Fin 1
s₄₅ₗ1059 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1060: 路径 (11, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1060 : Fin 3 → Fin 1
s₄₅ₗ1060 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1061: 路径 (11, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1061 : Fin 3 → Fin 1
s₄₅ₗ1061 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1062: 路径 (11, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1062 : Fin 3 → Fin 1
s₄₅ₗ1062 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1063: 路径 (11, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1063 : Fin 3 → Fin 1
s₄₅ₗ1063 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1064: 路径 (11, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1064 : Fin 1 → Fin 1
s₄₅ₗ1064 = (λ { fzero → fzero })

--   叶 1065: 路径 (11, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1065 : Fin 1 → Fin 1
s₄₅ₗ1065 = (λ { fzero → fzero })

--   叶 1066: 路径 (11, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1066 : Fin 3 → Fin 1
s₄₅ₗ1066 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1067: 路径 (11, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1067 : Fin 3 → Fin 1
s₄₅ₗ1067 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1068: 路径 (11, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1068 : Fin 3 → Fin 1
s₄₅ₗ1068 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1069: 路径 (11, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1069 : Fin 3 → Fin 1
s₄₅ₗ1069 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1070: 路径 (11, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1070 : Fin 1 → Fin 1
s₄₅ₗ1070 = (λ { fzero → fzero })

--   叶 1071: 路径 (11, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1071 : Fin 1 → Fin 1
s₄₅ₗ1071 = (λ { fzero → fzero })

--   叶 1072: 路径 (11, 8, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1072 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1072 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1072 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1072 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1072 fzero fzero = refl
orth₄₅ₗ1072 fzero (fsuc fzero) = refl
orth₄₅ₗ1072 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1072 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1072 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1072 = line-bound≡ B₄₅ A₄₅ₗ1072 9 refl

--   叶 1073: 路径 (11, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1073 : Fin 3 → Fin 1
s₄₅ₗ1073 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1074: 路径 (11, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1074 : Fin 3 → Fin 1
s₄₅ₗ1074 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1075: 路径 (11, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1075 : Fin 3 → Fin 1
s₄₅ₗ1075 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1076: 路径 (11, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1076 : Fin 3 → Fin 1
s₄₅ₗ1076 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1077: 路径 (11, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1077 : Fin 1 → Fin 1
s₄₅ₗ1077 = (λ { fzero → fzero })

--   叶 1078: 路径 (11, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1078 : Fin 1 → Fin 1
s₄₅ₗ1078 = (λ { fzero → fzero })

--   叶 1079: 路径 (11, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1079 : Fin 3 → Fin 1
s₄₅ₗ1079 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1080: 路径 (11, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1080 : Fin 3 → Fin 1
s₄₅ₗ1080 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1081: 路径 (11, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1081 : Fin 3 → Fin 1
s₄₅ₗ1081 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1082: 路径 (11, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1082 : Fin 3 → Fin 1
s₄₅ₗ1082 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1083: 路径 (11, 8, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1083 : Fin 1 → Fin 1
s₄₅ₗ1083 = (λ { fzero → fzero })

--   叶 1084: 路径 (11, 8, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1084 : Fin 1 → Fin 1
s₄₅ₗ1084 = (λ { fzero → fzero })

--   叶 1085: 路径 (11, 8, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1085 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1085 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1085 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1085 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1085 fzero fzero = refl
orth₄₅ₗ1085 fzero (fsuc fzero) = refl
orth₄₅ₗ1085 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1085 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1085 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1085 = line-bound≡ B₄₅ A₄₅ₗ1085 9 refl

--   叶 1086: 路径 (11, 8, 5, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1086 : Fin 3 → Fin 1
s₄₅ₗ1086 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1087: 路径 (11, 8, 5, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1087 : Fin 3 → Fin 1
s₄₅ₗ1087 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1088: 路径 (11, 8, 5, 5, 1, 1), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1088 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1088 fzero = vec₃ T₀ T₂ T₁
M₄₅ₗ1088 : Fin 6 → Fin 6
M₄₅ₗ1088 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ1088 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ1088 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ1088 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₄₅ₗ1088 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1088 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1088 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1088 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1088 q)) k)) ≡ T₀
orth₄₅ₗ1088 fzero fzero = refl
orth₄₅ₗ1088 fzero (fsuc fzero) = refl
orth₄₅ₗ1088 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1088 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1088 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1088 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1088-inj : ∀ q q′ → M₄₅ₗ1088 q ≡ M₄₅ₗ1088 q′ → q ≡ q′
M₄₅ₗ1088-inj fzero fzero refl = refl
M₄₅ₗ1088-inj fzero (fsuc fzero) ()
M₄₅ₗ1088-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1088-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1088-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1088-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1088-inj (fsuc fzero) fzero ()
M₄₅ₗ1088-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1088-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1088-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1088-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1088-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1088-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1088-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1088-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1088-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1088-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1088-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1088-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1088 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1088 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1088 = line-bound≡ B₄₅ A₄₅ₗ1088 6 refl

--   叶 1089: 路径 (11, 8, 5, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1089 : Fin 1 → Fin 1
s₄₅ₗ1089 = (λ { fzero → fzero })

--   叶 1090: 路径 (11, 8, 5, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1090 : Fin 1 → Fin 1
s₄₅ₗ1090 = (λ { fzero → fzero })

--   叶 1091: 路径 (11, 8, 5, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1091 : Fin 3 → Fin 1
s₄₅ₗ1091 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1092: 路径 (11, 8, 5, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1092 : Fin 3 → Fin 1
s₄₅ₗ1092 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1093: 路径 (11, 8, 5, 5, 4, 1, 1), 选格 [0, 1, 2, 3, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1093 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1093 fzero = vec₃ T₀ T₂ T₁
M₄₅ₗ1093 : Fin 6 → Fin 7
M₄₅ₗ1093 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ1093 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ1093 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ1093 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ1093 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1093 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1093 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1093 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1093 q)) k)) ≡ T₀
orth₄₅ₗ1093 fzero fzero = refl
orth₄₅ₗ1093 fzero (fsuc fzero) = refl
orth₄₅ₗ1093 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1093 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1093 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1093 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1093-inj : ∀ q q′ → M₄₅ₗ1093 q ≡ M₄₅ₗ1093 q′ → q ≡ q′
M₄₅ₗ1093-inj fzero fzero refl = refl
M₄₅ₗ1093-inj fzero (fsuc fzero) ()
M₄₅ₗ1093-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1093-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1093-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1093-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1093-inj (fsuc fzero) fzero ()
M₄₅ₗ1093-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1093-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1093-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1093-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1093-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1093-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1093-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1093-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1093-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1093-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1093-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1093-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1093 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1093 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1093 = line-bound≡ B₄₅ A₄₅ₗ1093 6 refl

--   叶 1094: 路径 (11, 8, 5, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1094 : Fin 1 → Fin 1
s₄₅ₗ1094 = (λ { fzero → fzero })

--   叶 1095: 路径 (11, 8, 5, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1095 : Fin 1 → Fin 1
s₄₅ₗ1095 = (λ { fzero → fzero })

--   叶 1096: 路径 (11, 8, 5, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1096 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1096 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1096 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1096 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1096 fzero fzero = refl
orth₄₅ₗ1096 fzero (fsuc fzero) = refl
orth₄₅ₗ1096 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1096 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1096 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1096 = line-bound≡ B₄₅ A₄₅ₗ1096 9 refl

--   叶 1097: 路径 (11, 8, 5, 5, 5), 选格 [2, 3, 4], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1097 : Fin 3 → Fin 1
s₄₅ₗ1097 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1098: 路径 (11, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1098 : Fin 3 → Fin 1
s₄₅ₗ1098 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1099: 路径 (11, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1099 : Fin 3 → Fin 1
s₄₅ₗ1099 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1100: 路径 (11, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1100 : Fin 3 → Fin 1
s₄₅ₗ1100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1101: 路径 (11, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1101 : Fin 3 → Fin 1
s₄₅ₗ1101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1102: 路径 (11, 8, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1102 : Fin 1 → Fin 1
s₄₅ₗ1102 = (λ { fzero → fzero })

--   叶 1103: 路径 (11, 8, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1103 : Fin 1 → Fin 1
s₄₅ₗ1103 = (λ { fzero → fzero })

--   叶 1104: 路径 (11, 8, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1104 : Fin 3 → Fin 1
s₄₅ₗ1104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1105: 路径 (11, 8, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1105 : Fin 3 → Fin 1
s₄₅ₗ1105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1106: 路径 (11, 8, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1106 : Fin 3 → Fin 1
s₄₅ₗ1106 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1107: 路径 (11, 8, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1107 : Fin 3 → Fin 1
s₄₅ₗ1107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1108: 路径 (11, 8, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1108 : Fin 1 → Fin 1
s₄₅ₗ1108 = (λ { fzero → fzero })

--   叶 1109: 路径 (11, 8, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1109 : Fin 1 → Fin 1
s₄₅ₗ1109 = (λ { fzero → fzero })

--   叶 1110: 路径 (11, 8, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1110 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1110 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1110 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1110 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1110 fzero fzero = refl
orth₄₅ₗ1110 fzero (fsuc fzero) = refl
orth₄₅ₗ1110 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1110 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1110 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1110 = line-bound≡ B₄₅ A₄₅ₗ1110 9 refl

--   叶 1111: 路径 (11, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1111 : Fin 3 → Fin 1
s₄₅ₗ1111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1112: 路径 (11, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1112 : Fin 3 → Fin 1
s₄₅ₗ1112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1113: 路径 (11, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1113 : Fin 3 → Fin 1
s₄₅ₗ1113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1114: 路径 (11, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1114 : Fin 3 → Fin 1
s₄₅ₗ1114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1115: 路径 (11, 8, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1115 : Fin 1 → Fin 1
s₄₅ₗ1115 = (λ { fzero → fzero })

--   叶 1116: 路径 (11, 8, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1116 : Fin 1 → Fin 1
s₄₅ₗ1116 = (λ { fzero → fzero })

--   叶 1117: 路径 (11, 8, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1117 : Fin 3 → Fin 1
s₄₅ₗ1117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1118: 路径 (11, 8, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1118 : Fin 3 → Fin 1
s₄₅ₗ1118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1119: 路径 (11, 8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1119 : Fin 3 → Fin 1
s₄₅ₗ1119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1120: 路径 (11, 8, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1120 : Fin 3 → Fin 1
s₄₅ₗ1120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1121: 路径 (11, 8, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1121 : Fin 1 → Fin 1
s₄₅ₗ1121 = (λ { fzero → fzero })

--   叶 1122: 路径 (11, 8, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1122 : Fin 1 → Fin 1
s₄₅ₗ1122 = (λ { fzero → fzero })

--   叶 1123: 路径 (11, 8, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1123 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1123 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1123 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1123 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1123 fzero fzero = refl
orth₄₅ₗ1123 fzero (fsuc fzero) = refl
orth₄₅ₗ1123 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1123 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1123 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1123 = line-bound≡ B₄₅ A₄₅ₗ1123 9 refl

--   叶 1124: 路径 (11, 8, 6, 5, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1124 : Fin 3 → Fin 1
s₄₅ₗ1124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1125: 路径 (11, 8, 6, 5, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1125 : Fin 3 → Fin 1
s₄₅ₗ1125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1126: 路径 (11, 8, 6, 5, 5, 1, 1), 选格 [0, 1, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1126 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1126 fzero = vec₃ T₀ T₂ T₁
M₄₅ₗ1126 : Fin 6 → Fin 7
M₄₅ₗ1126 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ1126 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ1126 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ1126 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₄₅ₗ1126 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1126 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1126 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1126 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1126 q)) k)) ≡ T₀
orth₄₅ₗ1126 fzero fzero = refl
orth₄₅ₗ1126 fzero (fsuc fzero) = refl
orth₄₅ₗ1126 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1126 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1126 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1126 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1126-inj : ∀ q q′ → M₄₅ₗ1126 q ≡ M₄₅ₗ1126 q′ → q ≡ q′
M₄₅ₗ1126-inj fzero fzero refl = refl
M₄₅ₗ1126-inj fzero (fsuc fzero) ()
M₄₅ₗ1126-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1126-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1126-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1126-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1126-inj (fsuc fzero) fzero ()
M₄₅ₗ1126-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1126-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1126-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1126-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1126-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1126-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1126-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1126-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1126-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1126-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1126-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1126-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1126 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1126 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1126 = line-bound≡ B₄₅ A₄₅ₗ1126 6 refl

--   叶 1127: 路径 (11, 8, 6, 5, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1127 : Fin 1 → Fin 1
s₄₅ₗ1127 = (λ { fzero → fzero })

--   叶 1128: 路径 (11, 8, 6, 5, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1128 : Fin 1 → Fin 1
s₄₅ₗ1128 = (λ { fzero → fzero })

--   叶 1129: 路径 (11, 8, 6, 5, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1129 : Fin 3 → Fin 1
s₄₅ₗ1129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1130: 路径 (11, 8, 6, 5, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1130 : Fin 3 → Fin 1
s₄₅ₗ1130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1131: 路径 (11, 8, 6, 5, 5, 4, 1, 1), 选格 [0, 1, 3, 4, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ1131 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1131 fzero = vec₃ T₀ T₂ T₁
M₄₅ₗ1131 : Fin 6 → Fin 8
M₄₅ₗ1131 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
M₄₅ₗ1131 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ1131 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ1131 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ1131 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ1131 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ1131 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ1131 c k) ⊗ (ω₄₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ1131 q)) k)) ≡ T₀
orth₄₅ₗ1131 fzero fzero = refl
orth₄₅ₗ1131 fzero (fsuc fzero) = refl
orth₄₅ₗ1131 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ1131 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ1131 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ1131 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ1131-inj : ∀ q q′ → M₄₅ₗ1131 q ≡ M₄₅ₗ1131 q′ → q ≡ q′
M₄₅ₗ1131-inj fzero fzero refl = refl
M₄₅ₗ1131-inj fzero (fsuc fzero) ()
M₄₅ₗ1131-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ1131-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1131-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1131-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1131-inj (fsuc fzero) fzero ()
M₄₅ₗ1131-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ1131-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ1131-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1131-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1131-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1131-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ1131-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ1131-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ1131-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1131-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1131-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ1131-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ1131 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1131 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ1131 = line-bound≡ B₄₅ A₄₅ₗ1131 6 refl

--   叶 1132: 路径 (11, 8, 6, 5, 5, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1132 : Fin 1 → Fin 1
s₄₅ₗ1132 = (λ { fzero → fzero })

--   叶 1133: 路径 (11, 8, 6, 5, 5, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1133 : Fin 1 → Fin 1
s₄₅ₗ1133 = (λ { fzero → fzero })

--   叶 1134: 路径 (11, 8, 6, 5, 5, 4, 4), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1134 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1134 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1134 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1134 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1134 fzero fzero = refl
orth₄₅ₗ1134 fzero (fsuc fzero) = refl
orth₄₅ₗ1134 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1134 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1134 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1134 = line-bound≡ B₄₅ A₄₅ₗ1134 9 refl

--   叶 1135: 路径 (11, 8, 6, 5, 5, 5), 选格 [3, 4, 5], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1135 : Fin 3 → Fin 1
s₄₅ₗ1135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1136: 路径 (11, 8, 6, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1136 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1136 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1136 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1136 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1136 fzero fzero = refl
orth₄₅ₗ1136 fzero (fsuc fzero) = refl
orth₄₅ₗ1136 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1136 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1136 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1136 = line-bound≡ B₄₅ A₄₅ₗ1136 9 refl

--   叶 1137: 路径 (11, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1137 : Fin 3 → Fin 1
s₄₅ₗ1137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1138: 路径 (11, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1138 : Fin 3 → Fin 1
s₄₅ₗ1138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1139: 路径 (11, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1139 : Fin 3 → Fin 1
s₄₅ₗ1139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1140: 路径 (11, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1140 : Fin 3 → Fin 1
s₄₅ₗ1140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1141: 路径 (11, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1141 : Fin 1 → Fin 1
s₄₅ₗ1141 = (λ { fzero → fzero })

--   叶 1142: 路径 (11, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1142 : Fin 1 → Fin 1
s₄₅ₗ1142 = (λ { fzero → fzero })

--   叶 1143: 路径 (11, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1143 : Fin 3 → Fin 1
s₄₅ₗ1143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1144: 路径 (11, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1144 : Fin 3 → Fin 1
s₄₅ₗ1144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1145: 路径 (11, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1145 : Fin 3 → Fin 1
s₄₅ₗ1145 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1146: 路径 (11, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1146 : Fin 3 → Fin 1
s₄₅ₗ1146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1147: 路径 (11, 8, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1147 : Fin 1 → Fin 1
s₄₅ₗ1147 = (λ { fzero → fzero })

--   叶 1148: 路径 (11, 8, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1148 : Fin 1 → Fin 1
s₄₅ₗ1148 = (λ { fzero → fzero })

--   叶 1149: 路径 (11, 8, 7, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1149 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1149 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1149 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1149 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1149 fzero fzero = refl
orth₄₅ₗ1149 fzero (fsuc fzero) = refl
orth₄₅ₗ1149 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1149 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1149 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1149 = line-bound≡ B₄₅ A₄₅ₗ1149 9 refl

--   叶 1150: 路径 (11, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1150 : Fin 3 → Fin 1
s₄₅ₗ1150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1151: 路径 (11, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1151 : Fin 3 → Fin 1
s₄₅ₗ1151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1152: 路径 (11, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1152 : Fin 3 → Fin 1
s₄₅ₗ1152 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1153: 路径 (11, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1153 : Fin 3 → Fin 1
s₄₅ₗ1153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1154: 路径 (11, 8, 7, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1154 : Fin 1 → Fin 1
s₄₅ₗ1154 = (λ { fzero → fzero })

--   叶 1155: 路径 (11, 8, 7, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1155 : Fin 1 → Fin 1
s₄₅ₗ1155 = (λ { fzero → fzero })

--   叶 1156: 路径 (11, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1156 : Fin 3 → Fin 1
s₄₅ₗ1156 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1157: 路径 (11, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1157 : Fin 3 → Fin 1
s₄₅ₗ1157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1158: 路径 (11, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1158 : Fin 3 → Fin 1
s₄₅ₗ1158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1159: 路径 (11, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1159 : Fin 3 → Fin 1
s₄₅ₗ1159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1160: 路径 (11, 8, 7, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1160 : Fin 1 → Fin 1
s₄₅ₗ1160 = (λ { fzero → fzero })

--   叶 1161: 路径 (11, 8, 7, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1161 : Fin 1 → Fin 1
s₄₅ₗ1161 = (λ { fzero → fzero })

--   叶 1162: 路径 (11, 8, 7, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1162 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1162 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1162 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1162 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1162 fzero fzero = refl
orth₄₅ₗ1162 fzero (fsuc fzero) = refl
orth₄₅ₗ1162 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1162 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1162 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1162 = line-bound≡ B₄₅ A₄₅ₗ1162 9 refl

--   叶 1163: 路径 (11, 8, 7, 5, 5), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1163 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1163 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1163 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1163 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1163 fzero fzero = refl
orth₄₅ₗ1163 fzero (fsuc fzero) = refl
orth₄₅ₗ1163 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1163 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1163 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1163 = line-bound≡ B₄₅ A₄₅ₗ1163 9 refl

--   叶 1164: 路径 (11, 8, 7, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1164 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1164 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1164 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1164 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1164 fzero fzero = refl
orth₄₅ₗ1164 fzero (fsuc fzero) = refl
orth₄₅ₗ1164 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1164 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1164 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1164 = line-bound≡ B₄₅ A₄₅ₗ1164 9 refl

--   叶 1165: 路径 (11, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1165 : Fin 2 → Fin 1
s₄₅ₗ1165 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1166: 路径 (11, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1166 : Fin 2 → Fin 1
s₄₅ₗ1166 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1167: 路径 (11, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1167 : Fin 3 → Fin 1
s₄₅ₗ1167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1168: 路径 (11, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1168 : Fin 3 → Fin 1
s₄₅ₗ1168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1169: 路径 (11, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1169 : Fin 3 → Fin 1
s₄₅ₗ1169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1170: 路径 (11, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1170 : Fin 3 → Fin 1
s₄₅ₗ1170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1171: 路径 (11, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1171 : Fin 1 → Fin 1
s₄₅ₗ1171 = (λ { fzero → fzero })

--   叶 1172: 路径 (11, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1172 : Fin 1 → Fin 1
s₄₅ₗ1172 = (λ { fzero → fzero })

--   叶 1173: 路径 (11, 9, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1173 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1173 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1173 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1173 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1173 fzero fzero = refl
orth₄₅ₗ1173 fzero (fsuc fzero) = refl
orth₄₅ₗ1173 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1173 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1173 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1173 = line-bound≡ B₄₅ A₄₅ₗ1173 9 refl

--   叶 1174: 路径 (11, 9, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1174 : Fin 3 → Fin 1
s₄₅ₗ1174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1175: 路径 (11, 9, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1175 : Fin 3 → Fin 1
s₄₅ₗ1175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1176: 路径 (11, 9, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1176 : Fin 3 → Fin 1
s₄₅ₗ1176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1177: 路径 (11, 9, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1177 : Fin 3 → Fin 1
s₄₅ₗ1177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1178: 路径 (11, 9, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1178 : Fin 1 → Fin 1
s₄₅ₗ1178 = (λ { fzero → fzero })

--   叶 1179: 路径 (11, 9, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1179 : Fin 1 → Fin 1
s₄₅ₗ1179 = (λ { fzero → fzero })

--   叶 1180: 路径 (11, 9, 5, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1180 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1180 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1180 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1180 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1180 fzero fzero = refl
orth₄₅ₗ1180 fzero (fsuc fzero) = refl
orth₄₅ₗ1180 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1180 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1180 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1180 = line-bound≡ B₄₅ A₄₅ₗ1180 9 refl

--   叶 1181: 路径 (11, 9, 5, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1181 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1181 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1181 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1181 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1181 fzero fzero = refl
orth₄₅ₗ1181 fzero (fsuc fzero) = refl
orth₄₅ₗ1181 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1181 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1181 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1181 = line-bound≡ B₄₅ A₄₅ₗ1181 9 refl

--   叶 1182: 路径 (11, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1182 : Fin 3 → Fin 1
s₄₅ₗ1182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1183: 路径 (11, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1183 : Fin 3 → Fin 1
s₄₅ₗ1183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1184: 路径 (11, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1184 : Fin 3 → Fin 1
s₄₅ₗ1184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1185: 路径 (11, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1185 : Fin 3 → Fin 1
s₄₅ₗ1185 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1186: 路径 (11, 9, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1186 : Fin 1 → Fin 1
s₄₅ₗ1186 = (λ { fzero → fzero })

--   叶 1187: 路径 (11, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1187 : Fin 1 → Fin 1
s₄₅ₗ1187 = (λ { fzero → fzero })

--   叶 1188: 路径 (11, 9, 6, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1188 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1188 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1188 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1188 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1188 fzero fzero = refl
orth₄₅ₗ1188 fzero (fsuc fzero) = refl
orth₄₅ₗ1188 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1188 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1188 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1188 = line-bound≡ B₄₅ A₄₅ₗ1188 9 refl

--   叶 1189: 路径 (11, 9, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1189 : Fin 3 → Fin 1
s₄₅ₗ1189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1190: 路径 (11, 9, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1190 : Fin 3 → Fin 1
s₄₅ₗ1190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1191: 路径 (11, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1191 : Fin 3 → Fin 1
s₄₅ₗ1191 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1192: 路径 (11, 9, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1192 : Fin 3 → Fin 1
s₄₅ₗ1192 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1193: 路径 (11, 9, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1193 : Fin 1 → Fin 1
s₄₅ₗ1193 = (λ { fzero → fzero })

--   叶 1194: 路径 (11, 9, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1194 : Fin 1 → Fin 1
s₄₅ₗ1194 = (λ { fzero → fzero })

--   叶 1195: 路径 (11, 9, 6, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1195 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1195 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1195 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1195 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1195 fzero fzero = refl
orth₄₅ₗ1195 fzero (fsuc fzero) = refl
orth₄₅ₗ1195 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1195 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1195 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1195 = line-bound≡ B₄₅ A₄₅ₗ1195 9 refl

--   叶 1196: 路径 (11, 9, 6, 5, 5), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1196 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1196 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1196 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1196 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1196 fzero fzero = refl
orth₄₅ₗ1196 fzero (fsuc fzero) = refl
orth₄₅ₗ1196 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1196 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1196 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1196 = line-bound≡ B₄₅ A₄₅ₗ1196 9 refl

--   叶 1197: 路径 (11, 9, 6, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1197 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1197 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1197 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1197 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1197 fzero fzero = refl
orth₄₅ₗ1197 fzero (fsuc fzero) = refl
orth₄₅ₗ1197 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1197 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1197 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1197 = line-bound≡ B₄₅ A₄₅ₗ1197 9 refl

--   叶 1198: 路径 (11, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1198 : Fin 3 → Fin 1
s₄₅ₗ1198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1199: 路径 (11, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1199 : Fin 3 → Fin 1
s₄₅ₗ1199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1200: 路径 (11, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1200 : Fin 3 → Fin 1
s₄₅ₗ1200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1201: 路径 (11, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1201 : Fin 3 → Fin 1
s₄₅ₗ1201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1202: 路径 (11, 9, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1202 : Fin 1 → Fin 1
s₄₅ₗ1202 = (λ { fzero → fzero })

--   叶 1203: 路径 (11, 9, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1203 : Fin 1 → Fin 1
s₄₅ₗ1203 = (λ { fzero → fzero })

--   叶 1204: 路径 (11, 9, 7, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1204 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1204 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1204 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1204 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1204 fzero fzero = refl
orth₄₅ₗ1204 fzero (fsuc fzero) = refl
orth₄₅ₗ1204 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1204 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1204 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1204 = line-bound≡ B₄₅ A₄₅ₗ1204 9 refl

--   叶 1205: 路径 (11, 9, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1205 : Fin 3 → Fin 1
s₄₅ₗ1205 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1206: 路径 (11, 9, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1206 : Fin 3 → Fin 1
s₄₅ₗ1206 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1207: 路径 (11, 9, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1207 : Fin 3 → Fin 1
s₄₅ₗ1207 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1208: 路径 (11, 9, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1208 : Fin 3 → Fin 1
s₄₅ₗ1208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1209: 路径 (11, 9, 7, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1209 : Fin 1 → Fin 1
s₄₅ₗ1209 = (λ { fzero → fzero })

--   叶 1210: 路径 (11, 9, 7, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1210 : Fin 1 → Fin 1
s₄₅ₗ1210 = (λ { fzero → fzero })

--   叶 1211: 路径 (11, 9, 7, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1211 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1211 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1211 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1211 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1211 fzero fzero = refl
orth₄₅ₗ1211 fzero (fsuc fzero) = refl
orth₄₅ₗ1211 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1211 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1211 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1211 = line-bound≡ B₄₅ A₄₅ₗ1211 9 refl

--   叶 1212: 路径 (11, 9, 7, 5, 5), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1212 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1212 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1212 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1212 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1212 fzero fzero = refl
orth₄₅ₗ1212 fzero (fsuc fzero) = refl
orth₄₅ₗ1212 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1212 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1212 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1212 = line-bound≡ B₄₅ A₄₅ₗ1212 9 refl

--   叶 1213: 路径 (11, 9, 7, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1213 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1213 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1213 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1213 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1213 fzero fzero = refl
orth₄₅ₗ1213 fzero (fsuc fzero) = refl
orth₄₅ₗ1213 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1213 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1213 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1213 = line-bound≡ B₄₅ A₄₅ₗ1213 9 refl

--   叶 1214: 路径 (11, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1214 : Fin 2 → Fin 1
s₄₅ₗ1214 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1215: 路径 (11, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1215 : Fin 3 → Fin 1
s₄₅ₗ1215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1216: 路径 (11, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1216 : Fin 3 → Fin 1
s₄₅ₗ1216 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1217: 路径 (11, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1217 : Fin 3 → Fin 1
s₄₅ₗ1217 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1218: 路径 (11, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1218 : Fin 3 → Fin 1
s₄₅ₗ1218 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1219: 路径 (11, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1219 : Fin 1 → Fin 1
s₄₅ₗ1219 = (λ { fzero → fzero })

--   叶 1220: 路径 (11, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1220 : Fin 1 → Fin 1
s₄₅ₗ1220 = (λ { fzero → fzero })

--   叶 1221: 路径 (11, 9, 8, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1221 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1221 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1221 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1221 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1221 fzero fzero = refl
orth₄₅ₗ1221 fzero (fsuc fzero) = refl
orth₄₅ₗ1221 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1221 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1221 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1221 = line-bound≡ B₄₅ A₄₅ₗ1221 9 refl

--   叶 1222: 路径 (11, 9, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1222 : Fin 3 → Fin 1
s₄₅ₗ1222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1223: 路径 (11, 9, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1223 : Fin 3 → Fin 1
s₄₅ₗ1223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1224: 路径 (11, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1224 : Fin 3 → Fin 1
s₄₅ₗ1224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1225: 路径 (11, 9, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1225 : Fin 3 → Fin 1
s₄₅ₗ1225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1226: 路径 (11, 9, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1226 : Fin 1 → Fin 1
s₄₅ₗ1226 = (λ { fzero → fzero })

--   叶 1227: 路径 (11, 9, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1227 : Fin 1 → Fin 1
s₄₅ₗ1227 = (λ { fzero → fzero })

--   叶 1228: 路径 (11, 9, 8, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1228 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1228 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1228 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1228 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1228 fzero fzero = refl
orth₄₅ₗ1228 fzero (fsuc fzero) = refl
orth₄₅ₗ1228 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1228 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1228 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1228 = line-bound≡ B₄₅ A₄₅ₗ1228 9 refl

--   叶 1229: 路径 (11, 9, 8, 5, 5), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1229 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1229 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1229 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1229 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1229 fzero fzero = refl
orth₄₅ₗ1229 fzero (fsuc fzero) = refl
orth₄₅ₗ1229 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1229 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1229 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1229 = line-bound≡ B₄₅ A₄₅ₗ1229 9 refl

--   叶 1230: 路径 (11, 9, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1230 : Fin 3 → Fin 1
s₄₅ₗ1230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1231: 路径 (11, 9, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1231 : Fin 3 → Fin 1
s₄₅ₗ1231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1232: 路径 (11, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1232 : Fin 3 → Fin 1
s₄₅ₗ1232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1233: 路径 (11, 9, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1233 : Fin 3 → Fin 1
s₄₅ₗ1233 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1234: 路径 (11, 9, 8, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1234 : Fin 1 → Fin 1
s₄₅ₗ1234 = (λ { fzero → fzero })

--   叶 1235: 路径 (11, 9, 8, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1235 : Fin 1 → Fin 1
s₄₅ₗ1235 = (λ { fzero → fzero })

--   叶 1236: 路径 (11, 9, 8, 6, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1236 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1236 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1236 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1236 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1236 fzero fzero = refl
orth₄₅ₗ1236 fzero (fsuc fzero) = refl
orth₄₅ₗ1236 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1236 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1236 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1236 = line-bound≡ B₄₅ A₄₅ₗ1236 9 refl

--   叶 1237: 路径 (11, 9, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1237 : Fin 3 → Fin 1
s₄₅ₗ1237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1238: 路径 (11, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1238 : Fin 3 → Fin 1
s₄₅ₗ1238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1239: 路径 (11, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1239 : Fin 3 → Fin 1
s₄₅ₗ1239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1240: 路径 (11, 9, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1240 : Fin 3 → Fin 1
s₄₅ₗ1240 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1241: 路径 (11, 9, 8, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1241 : Fin 1 → Fin 1
s₄₅ₗ1241 = (λ { fzero → fzero })

--   叶 1242: 路径 (11, 9, 8, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1242 : Fin 1 → Fin 1
s₄₅ₗ1242 = (λ { fzero → fzero })

--   叶 1243: 路径 (11, 9, 8, 6, 5, 4), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1243 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1243 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1243 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1243 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1243 fzero fzero = refl
orth₄₅ₗ1243 fzero (fsuc fzero) = refl
orth₄₅ₗ1243 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1243 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1243 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1243 = line-bound≡ B₄₅ A₄₅ₗ1243 9 refl

--   叶 1244: 路径 (11, 9, 8, 6, 5, 5), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1244 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1244 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1244 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1244 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1244 fzero fzero = refl
orth₄₅ₗ1244 fzero (fsuc fzero) = refl
orth₄₅ₗ1244 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1244 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1244 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1244 = line-bound≡ B₄₅ A₄₅ₗ1244 9 refl

--   叶 1245: 路径 (11, 9, 8, 6, 6), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1245 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1245 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1245 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1245 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1245 fzero fzero = refl
orth₄₅ₗ1245 fzero (fsuc fzero) = refl
orth₄₅ₗ1245 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1245 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1245 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1245 = line-bound≡ B₄₅ A₄₅ₗ1245 9 refl

--   叶 1246: 路径 (11, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1246 : Fin 3 → Fin 1
s₄₅ₗ1246 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1247: 路径 (11, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1247 : Fin 3 → Fin 1
s₄₅ₗ1247 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1248: 路径 (11, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1248 : Fin 3 → Fin 1
s₄₅ₗ1248 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1249: 路径 (11, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1249 : Fin 3 → Fin 1
s₄₅ₗ1249 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1250: 路径 (11, 9, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1250 : Fin 1 → Fin 1
s₄₅ₗ1250 = (λ { fzero → fzero })

--   叶 1251: 路径 (11, 9, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1251 : Fin 1 → Fin 1
s₄₅ₗ1251 = (λ { fzero → fzero })

--   叶 1252: 路径 (11, 9, 8, 7, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1252 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1252 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1252 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1252 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1252 fzero fzero = refl
orth₄₅ₗ1252 fzero (fsuc fzero) = refl
orth₄₅ₗ1252 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1252 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1252 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1252 = line-bound≡ B₄₅ A₄₅ₗ1252 9 refl

--   叶 1253: 路径 (11, 9, 8, 7, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1253 : Fin 3 → Fin 1
s₄₅ₗ1253 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1254: 路径 (11, 9, 8, 7, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1254 : Fin 3 → Fin 1
s₄₅ₗ1254 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1255: 路径 (11, 9, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1255 : Fin 3 → Fin 1
s₄₅ₗ1255 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1256: 路径 (11, 9, 8, 7, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1256 : Fin 3 → Fin 1
s₄₅ₗ1256 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1257: 路径 (11, 9, 8, 7, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1257 : Fin 1 → Fin 1
s₄₅ₗ1257 = (λ { fzero → fzero })

--   叶 1258: 路径 (11, 9, 8, 7, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1258 : Fin 1 → Fin 1
s₄₅ₗ1258 = (λ { fzero → fzero })

--   叶 1259: 路径 (11, 9, 8, 7, 5, 4), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1259 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1259 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1259 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1259 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1259 fzero fzero = refl
orth₄₅ₗ1259 fzero (fsuc fzero) = refl
orth₄₅ₗ1259 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1259 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1259 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1259 = line-bound≡ B₄₅ A₄₅ₗ1259 9 refl

--   叶 1260: 路径 (11, 9, 8, 7, 5, 5), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1260 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1260 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1260 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1260 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1260 fzero fzero = refl
orth₄₅ₗ1260 fzero (fsuc fzero) = refl
orth₄₅ₗ1260 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1260 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1260 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1260 = line-bound≡ B₄₅ A₄₅ₗ1260 9 refl

--   叶 1261: 路径 (11, 9, 8, 7, 6), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1261 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1261 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1261 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1261 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1261 fzero fzero = refl
orth₄₅ₗ1261 fzero (fsuc fzero) = refl
orth₄₅ₗ1261 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1261 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1261 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1261 = line-bound≡ B₄₅ A₄₅ₗ1261 9 refl

--   叶 1262: 路径 (11, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1262 : Fin 2 → Fin 1
s₄₅ₗ1262 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1263: 路径 (11, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1263 : Fin 2 → Fin 1
s₄₅ₗ1263 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1264: 路径 (11, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1264 : Fin 2 → Fin 1
s₄₅ₗ1264 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1265: 路径 (11, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1265 : Fin 3 → Fin 1
s₄₅ₗ1265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1266: 路径 (11, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1266 : Fin 3 → Fin 1
s₄₅ₗ1266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1267: 路径 (11, 10, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1267 : Fin 3 → Fin 1
s₄₅ₗ1267 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1268: 路径 (11, 10, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1268 : Fin 3 → Fin 1
s₄₅ₗ1268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1269: 路径 (11, 10, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1269 : Fin 1 → Fin 1
s₄₅ₗ1269 = (λ { fzero → fzero })

--   叶 1270: 路径 (11, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1270 : Fin 1 → Fin 1
s₄₅ₗ1270 = (λ { fzero → fzero })

--   叶 1271: 路径 (11, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1271 : Fin 3 → Fin 1
s₄₅ₗ1271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1272: 路径 (11, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1272 : Fin 3 → Fin 1
s₄₅ₗ1272 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1273: 路径 (11, 10, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1273 : Fin 3 → Fin 1
s₄₅ₗ1273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1274: 路径 (11, 10, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1274 : Fin 3 → Fin 1
s₄₅ₗ1274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1275: 路径 (11, 10, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1275 : Fin 1 → Fin 1
s₄₅ₗ1275 = (λ { fzero → fzero })

--   叶 1276: 路径 (11, 10, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1276 : Fin 1 → Fin 1
s₄₅ₗ1276 = (λ { fzero → fzero })

--   叶 1277: 路径 (11, 10, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1277 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1277 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1277 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1277 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1277 fzero fzero = refl
orth₄₅ₗ1277 fzero (fsuc fzero) = refl
orth₄₅ₗ1277 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1277 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1277 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1277 = line-bound≡ B₄₅ A₄₅ₗ1277 9 refl

--   叶 1278: 路径 (11, 10, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1278 : Fin 3 → Fin 1
s₄₅ₗ1278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1279: 路径 (11, 10, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1279 : Fin 3 → Fin 1
s₄₅ₗ1279 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1280: 路径 (11, 10, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1280 : Fin 3 → Fin 1
s₄₅ₗ1280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1281: 路径 (11, 10, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1281 : Fin 3 → Fin 1
s₄₅ₗ1281 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1282: 路径 (11, 10, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1282 : Fin 1 → Fin 1
s₄₅ₗ1282 = (λ { fzero → fzero })

--   叶 1283: 路径 (11, 10, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1283 : Fin 1 → Fin 1
s₄₅ₗ1283 = (λ { fzero → fzero })

--   叶 1284: 路径 (11, 10, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1284 : Fin 3 → Fin 1
s₄₅ₗ1284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1285: 路径 (11, 10, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1285 : Fin 3 → Fin 1
s₄₅ₗ1285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1286: 路径 (11, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1286 : Fin 3 → Fin 1
s₄₅ₗ1286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1287: 路径 (11, 10, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1287 : Fin 3 → Fin 1
s₄₅ₗ1287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1288: 路径 (11, 10, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1288 : Fin 1 → Fin 1
s₄₅ₗ1288 = (λ { fzero → fzero })

--   叶 1289: 路径 (11, 10, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1289 : Fin 1 → Fin 1
s₄₅ₗ1289 = (λ { fzero → fzero })

--   叶 1290: 路径 (11, 10, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1290 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1290 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1290 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1290 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1290 fzero fzero = refl
orth₄₅ₗ1290 fzero (fsuc fzero) = refl
orth₄₅ₗ1290 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1290 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1290 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1290 = line-bound≡ B₄₅ A₄₅ₗ1290 9 refl

--   叶 1291: 路径 (11, 10, 5, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1291 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1291 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1291 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1291 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1291 fzero fzero = refl
orth₄₅ₗ1291 fzero (fsuc fzero) = refl
orth₄₅ₗ1291 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1291 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1291 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1291 = line-bound≡ B₄₅ A₄₅ₗ1291 9 refl

--   叶 1292: 路径 (11, 10, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1292 : Fin 3 → Fin 1
s₄₅ₗ1292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1293: 路径 (11, 10, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1293 : Fin 3 → Fin 1
s₄₅ₗ1293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1294: 路径 (11, 10, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1294 : Fin 3 → Fin 1
s₄₅ₗ1294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1295: 路径 (11, 10, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1295 : Fin 3 → Fin 1
s₄₅ₗ1295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1296: 路径 (11, 10, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1296 : Fin 1 → Fin 1
s₄₅ₗ1296 = (λ { fzero → fzero })

--   叶 1297: 路径 (11, 10, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1297 : Fin 1 → Fin 1
s₄₅ₗ1297 = (λ { fzero → fzero })

--   叶 1298: 路径 (11, 10, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1298 : Fin 3 → Fin 1
s₄₅ₗ1298 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1299: 路径 (11, 10, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1299 : Fin 3 → Fin 1
s₄₅ₗ1299 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1300: 路径 (11, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1300 : Fin 3 → Fin 1
s₄₅ₗ1300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1301: 路径 (11, 10, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1301 : Fin 3 → Fin 1
s₄₅ₗ1301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1302: 路径 (11, 10, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1302 : Fin 1 → Fin 1
s₄₅ₗ1302 = (λ { fzero → fzero })

--   叶 1303: 路径 (11, 10, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1303 : Fin 1 → Fin 1
s₄₅ₗ1303 = (λ { fzero → fzero })

--   叶 1304: 路径 (11, 10, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1304 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1304 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1304 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1304 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1304 fzero fzero = refl
orth₄₅ₗ1304 fzero (fsuc fzero) = refl
orth₄₅ₗ1304 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1304 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1304 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1304 = line-bound≡ B₄₅ A₄₅ₗ1304 9 refl

--   叶 1305: 路径 (11, 10, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1305 : Fin 3 → Fin 1
s₄₅ₗ1305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1306: 路径 (11, 10, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1306 : Fin 3 → Fin 1
s₄₅ₗ1306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1307: 路径 (11, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1307 : Fin 3 → Fin 1
s₄₅ₗ1307 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1308: 路径 (11, 10, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1308 : Fin 3 → Fin 1
s₄₅ₗ1308 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1309: 路径 (11, 10, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1309 : Fin 1 → Fin 1
s₄₅ₗ1309 = (λ { fzero → fzero })

--   叶 1310: 路径 (11, 10, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1310 : Fin 1 → Fin 1
s₄₅ₗ1310 = (λ { fzero → fzero })

--   叶 1311: 路径 (11, 10, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1311 : Fin 3 → Fin 1
s₄₅ₗ1311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1312: 路径 (11, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1312 : Fin 3 → Fin 1
s₄₅ₗ1312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1313: 路径 (11, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1313 : Fin 3 → Fin 1
s₄₅ₗ1313 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1314: 路径 (11, 10, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1314 : Fin 3 → Fin 1
s₄₅ₗ1314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1315: 路径 (11, 10, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1315 : Fin 1 → Fin 1
s₄₅ₗ1315 = (λ { fzero → fzero })

--   叶 1316: 路径 (11, 10, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1316 : Fin 1 → Fin 1
s₄₅ₗ1316 = (λ { fzero → fzero })

--   叶 1317: 路径 (11, 10, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1317 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1317 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1317 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1317 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1317 fzero fzero = refl
orth₄₅ₗ1317 fzero (fsuc fzero) = refl
orth₄₅ₗ1317 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1317 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1317 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1317 = line-bound≡ B₄₅ A₄₅ₗ1317 9 refl

--   叶 1318: 路径 (11, 10, 6, 5, 5), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1318 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1318 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1318 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1318 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1318 fzero fzero = refl
orth₄₅ₗ1318 fzero (fsuc fzero) = refl
orth₄₅ₗ1318 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1318 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1318 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1318 = line-bound≡ B₄₅ A₄₅ₗ1318 9 refl

--   叶 1319: 路径 (11, 10, 6, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1319 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1319 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1319 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1319 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1319 fzero fzero = refl
orth₄₅ₗ1319 fzero (fsuc fzero) = refl
orth₄₅ₗ1319 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1319 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1319 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1319 = line-bound≡ B₄₅ A₄₅ₗ1319 9 refl

--   叶 1320: 路径 (11, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1320 : Fin 3 → Fin 1
s₄₅ₗ1320 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1321: 路径 (11, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1321 : Fin 3 → Fin 1
s₄₅ₗ1321 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1322: 路径 (11, 10, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1322 : Fin 3 → Fin 1
s₄₅ₗ1322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1323: 路径 (11, 10, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1323 : Fin 3 → Fin 1
s₄₅ₗ1323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1324: 路径 (11, 10, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1324 : Fin 1 → Fin 1
s₄₅ₗ1324 = (λ { fzero → fzero })

--   叶 1325: 路径 (11, 10, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1325 : Fin 1 → Fin 1
s₄₅ₗ1325 = (λ { fzero → fzero })

--   叶 1326: 路径 (11, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1326 : Fin 3 → Fin 1
s₄₅ₗ1326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1327: 路径 (11, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1327 : Fin 3 → Fin 1
s₄₅ₗ1327 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1328: 路径 (11, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1328 : Fin 3 → Fin 1
s₄₅ₗ1328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1329: 路径 (11, 10, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1329 : Fin 3 → Fin 1
s₄₅ₗ1329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1330: 路径 (11, 10, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1330 : Fin 1 → Fin 1
s₄₅ₗ1330 = (λ { fzero → fzero })

--   叶 1331: 路径 (11, 10, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1331 : Fin 1 → Fin 1
s₄₅ₗ1331 = (λ { fzero → fzero })

--   叶 1332: 路径 (11, 10, 7, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1332 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1332 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1332 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1332 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1332 fzero fzero = refl
orth₄₅ₗ1332 fzero (fsuc fzero) = refl
orth₄₅ₗ1332 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1332 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1332 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1332 = line-bound≡ B₄₅ A₄₅ₗ1332 9 refl

--   叶 1333: 路径 (11, 10, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1333 : Fin 3 → Fin 1
s₄₅ₗ1333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1334: 路径 (11, 10, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1334 : Fin 3 → Fin 1
s₄₅ₗ1334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1335: 路径 (11, 10, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1335 : Fin 3 → Fin 1
s₄₅ₗ1335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1336: 路径 (11, 10, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1336 : Fin 3 → Fin 1
s₄₅ₗ1336 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1337: 路径 (11, 10, 7, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1337 : Fin 1 → Fin 1
s₄₅ₗ1337 = (λ { fzero → fzero })

--   叶 1338: 路径 (11, 10, 7, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1338 : Fin 1 → Fin 1
s₄₅ₗ1338 = (λ { fzero → fzero })

--   叶 1339: 路径 (11, 10, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1339 : Fin 3 → Fin 1
s₄₅ₗ1339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1340: 路径 (11, 10, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1340 : Fin 3 → Fin 1
s₄₅ₗ1340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1341: 路径 (11, 10, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1341 : Fin 3 → Fin 1
s₄₅ₗ1341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1342: 路径 (11, 10, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1342 : Fin 3 → Fin 1
s₄₅ₗ1342 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1343: 路径 (11, 10, 7, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1343 : Fin 1 → Fin 1
s₄₅ₗ1343 = (λ { fzero → fzero })

--   叶 1344: 路径 (11, 10, 7, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1344 : Fin 1 → Fin 1
s₄₅ₗ1344 = (λ { fzero → fzero })

--   叶 1345: 路径 (11, 10, 7, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1345 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1345 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1345 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1345 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1345 fzero fzero = refl
orth₄₅ₗ1345 fzero (fsuc fzero) = refl
orth₄₅ₗ1345 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1345 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1345 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1345 = line-bound≡ B₄₅ A₄₅ₗ1345 9 refl

--   叶 1346: 路径 (11, 10, 7, 5, 5), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1346 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1346 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1346 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1346 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1346 fzero fzero = refl
orth₄₅ₗ1346 fzero (fsuc fzero) = refl
orth₄₅ₗ1346 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1346 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1346 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1346 = line-bound≡ B₄₅ A₄₅ₗ1346 9 refl

--   叶 1347: 路径 (11, 10, 7, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1347 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1347 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1347 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1347 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1347 fzero fzero = refl
orth₄₅ₗ1347 fzero (fsuc fzero) = refl
orth₄₅ₗ1347 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1347 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1347 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1347 = line-bound≡ B₄₅ A₄₅ₗ1347 9 refl

--   叶 1348: 路径 (11, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1348 : Fin 2 → Fin 1
s₄₅ₗ1348 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1349: 路径 (11, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1349 : Fin 3 → Fin 1
s₄₅ₗ1349 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1350: 路径 (11, 10, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1350 : Fin 3 → Fin 1
s₄₅ₗ1350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1351: 路径 (11, 10, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1351 : Fin 3 → Fin 1
s₄₅ₗ1351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1352: 路径 (11, 10, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1352 : Fin 3 → Fin 1
s₄₅ₗ1352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1353: 路径 (11, 10, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1353 : Fin 1 → Fin 1
s₄₅ₗ1353 = (λ { fzero → fzero })

--   叶 1354: 路径 (11, 10, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1354 : Fin 1 → Fin 1
s₄₅ₗ1354 = (λ { fzero → fzero })

--   叶 1355: 路径 (11, 10, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1355 : Fin 3 → Fin 1
s₄₅ₗ1355 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1356: 路径 (11, 10, 8, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1356 : Fin 3 → Fin 1
s₄₅ₗ1356 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1357: 路径 (11, 10, 8, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1357 : Fin 3 → Fin 1
s₄₅ₗ1357 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1358: 路径 (11, 10, 8, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1358 : Fin 3 → Fin 1
s₄₅ₗ1358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1359: 路径 (11, 10, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1359 : Fin 1 → Fin 1
s₄₅ₗ1359 = (λ { fzero → fzero })

--   叶 1360: 路径 (11, 10, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1360 : Fin 1 → Fin 1
s₄₅ₗ1360 = (λ { fzero → fzero })

--   叶 1361: 路径 (11, 10, 8, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1361 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1361 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1361 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1361 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1361 fzero fzero = refl
orth₄₅ₗ1361 fzero (fsuc fzero) = refl
orth₄₅ₗ1361 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1361 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1361 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1361 = line-bound≡ B₄₅ A₄₅ₗ1361 9 refl

--   叶 1362: 路径 (11, 10, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1362 : Fin 3 → Fin 1
s₄₅ₗ1362 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1363: 路径 (11, 10, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1363 : Fin 3 → Fin 1
s₄₅ₗ1363 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1364: 路径 (11, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1364 : Fin 3 → Fin 1
s₄₅ₗ1364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1365: 路径 (11, 10, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1365 : Fin 3 → Fin 1
s₄₅ₗ1365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1366: 路径 (11, 10, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1366 : Fin 1 → Fin 1
s₄₅ₗ1366 = (λ { fzero → fzero })

--   叶 1367: 路径 (11, 10, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1367 : Fin 1 → Fin 1
s₄₅ₗ1367 = (λ { fzero → fzero })

--   叶 1368: 路径 (11, 10, 8, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1368 : Fin 3 → Fin 1
s₄₅ₗ1368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1369: 路径 (11, 10, 8, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1369 : Fin 3 → Fin 1
s₄₅ₗ1369 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1370: 路径 (11, 10, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1370 : Fin 3 → Fin 1
s₄₅ₗ1370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1371: 路径 (11, 10, 8, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1371 : Fin 3 → Fin 1
s₄₅ₗ1371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1372: 路径 (11, 10, 8, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1372 : Fin 1 → Fin 1
s₄₅ₗ1372 = (λ { fzero → fzero })

--   叶 1373: 路径 (11, 10, 8, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1373 : Fin 1 → Fin 1
s₄₅ₗ1373 = (λ { fzero → fzero })

--   叶 1374: 路径 (11, 10, 8, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1374 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1374 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1374 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1374 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1374 fzero fzero = refl
orth₄₅ₗ1374 fzero (fsuc fzero) = refl
orth₄₅ₗ1374 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1374 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1374 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1374 = line-bound≡ B₄₅ A₄₅ₗ1374 9 refl

--   叶 1375: 路径 (11, 10, 8, 5, 5), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1375 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1375 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1375 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1375 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1375 fzero fzero = refl
orth₄₅ₗ1375 fzero (fsuc fzero) = refl
orth₄₅ₗ1375 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1375 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1375 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1375 = line-bound≡ B₄₅ A₄₅ₗ1375 9 refl

--   叶 1376: 路径 (11, 10, 8, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1376 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1376 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1376 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1376 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1376 fzero fzero = refl
orth₄₅ₗ1376 fzero (fsuc fzero) = refl
orth₄₅ₗ1376 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1376 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1376 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1376 = line-bound≡ B₄₅ A₄₅ₗ1376 9 refl

--   叶 1377: 路径 (11, 10, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1377 : Fin 3 → Fin 1
s₄₅ₗ1377 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1378: 路径 (11, 10, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1378 : Fin 3 → Fin 1
s₄₅ₗ1378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1379: 路径 (11, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1379 : Fin 3 → Fin 1
s₄₅ₗ1379 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1380: 路径 (11, 10, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1380 : Fin 3 → Fin 1
s₄₅ₗ1380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1381: 路径 (11, 10, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1381 : Fin 1 → Fin 1
s₄₅ₗ1381 = (λ { fzero → fzero })

--   叶 1382: 路径 (11, 10, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1382 : Fin 1 → Fin 1
s₄₅ₗ1382 = (λ { fzero → fzero })

--   叶 1383: 路径 (11, 10, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1383 : Fin 3 → Fin 1
s₄₅ₗ1383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1384: 路径 (11, 10, 8, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1384 : Fin 3 → Fin 1
s₄₅ₗ1384 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1385: 路径 (11, 10, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1385 : Fin 3 → Fin 1
s₄₅ₗ1385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1386: 路径 (11, 10, 8, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1386 : Fin 3 → Fin 1
s₄₅ₗ1386 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1387: 路径 (11, 10, 8, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1387 : Fin 1 → Fin 1
s₄₅ₗ1387 = (λ { fzero → fzero })

--   叶 1388: 路径 (11, 10, 8, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1388 : Fin 1 → Fin 1
s₄₅ₗ1388 = (λ { fzero → fzero })

--   叶 1389: 路径 (11, 10, 8, 7, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1389 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1389 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1389 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1389 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1389 fzero fzero = refl
orth₄₅ₗ1389 fzero (fsuc fzero) = refl
orth₄₅ₗ1389 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1389 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1389 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1389 = line-bound≡ B₄₅ A₄₅ₗ1389 9 refl

--   叶 1390: 路径 (11, 10, 8, 7, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1390 : Fin 3 → Fin 1
s₄₅ₗ1390 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1391: 路径 (11, 10, 8, 7, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1391 : Fin 3 → Fin 1
s₄₅ₗ1391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1392: 路径 (11, 10, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1392 : Fin 3 → Fin 1
s₄₅ₗ1392 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1393: 路径 (11, 10, 8, 7, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1393 : Fin 3 → Fin 1
s₄₅ₗ1393 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1394: 路径 (11, 10, 8, 7, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1394 : Fin 1 → Fin 1
s₄₅ₗ1394 = (λ { fzero → fzero })

--   叶 1395: 路径 (11, 10, 8, 7, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1395 : Fin 1 → Fin 1
s₄₅ₗ1395 = (λ { fzero → fzero })

--   叶 1396: 路径 (11, 10, 8, 7, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1396 : Fin 3 → Fin 1
s₄₅ₗ1396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1397: 路径 (11, 10, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1397 : Fin 3 → Fin 1
s₄₅ₗ1397 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1398: 路径 (11, 10, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1398 : Fin 3 → Fin 1
s₄₅ₗ1398 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1399: 路径 (11, 10, 8, 7, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1399 : Fin 3 → Fin 1
s₄₅ₗ1399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1400: 路径 (11, 10, 8, 7, 5, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1400 : Fin 1 → Fin 1
s₄₅ₗ1400 = (λ { fzero → fzero })

--   叶 1401: 路径 (11, 10, 8, 7, 5, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1401 : Fin 1 → Fin 1
s₄₅ₗ1401 = (λ { fzero → fzero })

--   叶 1402: 路径 (11, 10, 8, 7, 5, 4, 4), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1402 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1402 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1402 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1402 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1402 fzero fzero = refl
orth₄₅ₗ1402 fzero (fsuc fzero) = refl
orth₄₅ₗ1402 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1402 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1402 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1402 = line-bound≡ B₄₅ A₄₅ₗ1402 9 refl

--   叶 1403: 路径 (11, 10, 8, 7, 5, 5), 选格 [3, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1403 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1403 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ1403 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1403 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1403 fzero fzero = refl
orth₄₅ₗ1403 fzero (fsuc fzero) = refl
orth₄₅ₗ1403 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1403 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1403 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1403 = line-bound≡ B₄₅ A₄₅ₗ1403 9 refl

--   叶 1404: 路径 (11, 10, 8, 7, 6), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1404 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1404 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1404 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1404 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1404 fzero fzero = refl
orth₄₅ₗ1404 fzero (fsuc fzero) = refl
orth₄₅ₗ1404 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1404 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1404 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1404 = line-bound≡ B₄₅ A₄₅ₗ1404 9 refl

--   叶 1405: 路径 (11, 10, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1405 : Fin 2 → Fin 1
s₄₅ₗ1405 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1406: 路径 (11, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1406 : Fin 2 → Fin 1
s₄₅ₗ1406 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1407: 路径 (11, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1407 : Fin 3 → Fin 1
s₄₅ₗ1407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1408: 路径 (11, 10, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1408 : Fin 3 → Fin 1
s₄₅ₗ1408 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1409: 路径 (11, 10, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1409 : Fin 3 → Fin 1
s₄₅ₗ1409 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1410: 路径 (11, 10, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1410 : Fin 3 → Fin 1
s₄₅ₗ1410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1411: 路径 (11, 10, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1411 : Fin 1 → Fin 1
s₄₅ₗ1411 = (λ { fzero → fzero })

--   叶 1412: 路径 (11, 10, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1412 : Fin 1 → Fin 1
s₄₅ₗ1412 = (λ { fzero → fzero })

--   叶 1413: 路径 (11, 10, 9, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1413 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1413 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1413 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1413 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1413 fzero fzero = refl
orth₄₅ₗ1413 fzero (fsuc fzero) = refl
orth₄₅ₗ1413 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1413 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1413 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1413 = line-bound≡ B₄₅ A₄₅ₗ1413 9 refl

--   叶 1414: 路径 (11, 10, 9, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1414 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1414 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1414 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1414 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1414 fzero fzero = refl
orth₄₅ₗ1414 fzero (fsuc fzero) = refl
orth₄₅ₗ1414 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1414 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1414 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1414 = line-bound≡ B₄₅ A₄₅ₗ1414 9 refl

--   叶 1415: 路径 (11, 10, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1415 : Fin 3 → Fin 1
s₄₅ₗ1415 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1416: 路径 (11, 10, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1416 : Fin 3 → Fin 1
s₄₅ₗ1416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1417: 路径 (11, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1417 : Fin 3 → Fin 1
s₄₅ₗ1417 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1418: 路径 (11, 10, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1418 : Fin 3 → Fin 1
s₄₅ₗ1418 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1419: 路径 (11, 10, 9, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1419 : Fin 1 → Fin 1
s₄₅ₗ1419 = (λ { fzero → fzero })

--   叶 1420: 路径 (11, 10, 9, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1420 : Fin 1 → Fin 1
s₄₅ₗ1420 = (λ { fzero → fzero })

--   叶 1421: 路径 (11, 10, 9, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1421 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1421 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1421 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1421 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1421 fzero fzero = refl
orth₄₅ₗ1421 fzero (fsuc fzero) = refl
orth₄₅ₗ1421 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1421 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1421 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1421 = line-bound≡ B₄₅ A₄₅ₗ1421 9 refl

--   叶 1422: 路径 (11, 10, 9, 6, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1422 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1422 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1422 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1422 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1422 fzero fzero = refl
orth₄₅ₗ1422 fzero (fsuc fzero) = refl
orth₄₅ₗ1422 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1422 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1422 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1422 = line-bound≡ B₄₅ A₄₅ₗ1422 9 refl

--   叶 1423: 路径 (11, 10, 9, 6, 6), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1423 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1423 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1423 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1423 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1423 fzero fzero = refl
orth₄₅ₗ1423 fzero (fsuc fzero) = refl
orth₄₅ₗ1423 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1423 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1423 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1423 = line-bound≡ B₄₅ A₄₅ₗ1423 9 refl

--   叶 1424: 路径 (11, 10, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1424 : Fin 3 → Fin 1
s₄₅ₗ1424 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1425: 路径 (11, 10, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1425 : Fin 3 → Fin 1
s₄₅ₗ1425 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1426: 路径 (11, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1426 : Fin 3 → Fin 1
s₄₅ₗ1426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1427: 路径 (11, 10, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1427 : Fin 3 → Fin 1
s₄₅ₗ1427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1428: 路径 (11, 10, 9, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1428 : Fin 1 → Fin 1
s₄₅ₗ1428 = (λ { fzero → fzero })

--   叶 1429: 路径 (11, 10, 9, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1429 : Fin 1 → Fin 1
s₄₅ₗ1429 = (λ { fzero → fzero })

--   叶 1430: 路径 (11, 10, 9, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1430 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1430 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1430 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1430 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1430 fzero fzero = refl
orth₄₅ₗ1430 fzero (fsuc fzero) = refl
orth₄₅ₗ1430 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1430 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1430 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1430 = line-bound≡ B₄₅ A₄₅ₗ1430 9 refl

--   叶 1431: 路径 (11, 10, 9, 7, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1431 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1431 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1431 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1431 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1431 fzero fzero = refl
orth₄₅ₗ1431 fzero (fsuc fzero) = refl
orth₄₅ₗ1431 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1431 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1431 = line-bound≡ B₄₅ A₄₅ₗ1431 9 refl

--   叶 1432: 路径 (11, 10, 9, 7, 6), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1432 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1432 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1432 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1432 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1432 fzero fzero = refl
orth₄₅ₗ1432 fzero (fsuc fzero) = refl
orth₄₅ₗ1432 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1432 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1432 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1432 = line-bound≡ B₄₅ A₄₅ₗ1432 9 refl

--   叶 1433: 路径 (11, 10, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1433 : Fin 2 → Fin 1
s₄₅ₗ1433 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1434: 路径 (11, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1434 : Fin 3 → Fin 1
s₄₅ₗ1434 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1435: 路径 (11, 10, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1435 : Fin 3 → Fin 1
s₄₅ₗ1435 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1436: 路径 (11, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1436 : Fin 3 → Fin 1
s₄₅ₗ1436 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1437: 路径 (11, 10, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1437 : Fin 3 → Fin 1
s₄₅ₗ1437 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1438: 路径 (11, 10, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1438 : Fin 1 → Fin 1
s₄₅ₗ1438 = (λ { fzero → fzero })

--   叶 1439: 路径 (11, 10, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1439 : Fin 1 → Fin 1
s₄₅ₗ1439 = (λ { fzero → fzero })

--   叶 1440: 路径 (11, 10, 9, 8, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1440 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1440 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1440 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1440 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1440 fzero fzero = refl
orth₄₅ₗ1440 fzero (fsuc fzero) = refl
orth₄₅ₗ1440 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1440 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1440 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1440 = line-bound≡ B₄₅ A₄₅ₗ1440 9 refl

--   叶 1441: 路径 (11, 10, 9, 8, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1441 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1441 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1441 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1441 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ1441 fzero fzero = refl
orth₄₅ₗ1441 fzero (fsuc fzero) = refl
orth₄₅ₗ1441 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1441 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1441 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1441 = line-bound≡ B₄₅ A₄₅ₗ1441 9 refl

--   叶 1442: 路径 (11, 10, 9, 8, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1442 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1442 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ1442 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1442 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1442 fzero fzero = refl
orth₄₅ₗ1442 fzero (fsuc fzero) = refl
orth₄₅ₗ1442 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1442 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1442 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1442 = line-bound≡ B₄₅ A₄₅ₗ1442 9 refl

--   叶 1443: 路径 (11, 10, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1443 : Fin 3 → Fin 1
s₄₅ₗ1443 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1444: 路径 (11, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1444 : Fin 3 → Fin 1
s₄₅ₗ1444 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1445: 路径 (11, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1445 : Fin 3 → Fin 1
s₄₅ₗ1445 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1446: 路径 (11, 10, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1446 : Fin 3 → Fin 1
s₄₅ₗ1446 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1447: 路径 (11, 10, 9, 8, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1447 : Fin 1 → Fin 1
s₄₅ₗ1447 = (λ { fzero → fzero })

--   叶 1448: 路径 (11, 10, 9, 8, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ1448 : Fin 1 → Fin 1
s₄₅ₗ1448 = (λ { fzero → fzero })

--   叶 1449: 路径 (11, 10, 9, 8, 7, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1449 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1449 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ1449 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1449 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1449 fzero fzero = refl
orth₄₅ₗ1449 fzero (fsuc fzero) = refl
orth₄₅ₗ1449 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1449 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1449 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1449 = line-bound≡ B₄₅ A₄₅ₗ1449 9 refl

--   叶 1450: 路径 (11, 10, 9, 8, 7, 5), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1450 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1450 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ1450 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1450 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ1450 fzero fzero = refl
orth₄₅ₗ1450 fzero (fsuc fzero) = refl
orth₄₅ₗ1450 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1450 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1450 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1450 = line-bound≡ B₄₅ A₄₅ₗ1450 9 refl

--   叶 1451: 路径 (11, 10, 9, 8, 7, 6), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ1451 : Fin 1 → Fin 3 → Trit
A₄₅ₗ1451 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ1451 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ1451 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1451 fzero fzero = refl
orth₄₅ₗ1451 fzero (fsuc fzero) = refl
orth₄₅ₗ1451 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ1451 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ1451 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ1451 = line-bound≡ B₄₅ A₄₅ₗ1451 9 refl

--   叶 1452: 路径 (11, 10, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1452 : Fin 2 → Fin 1
s₄₅ₗ1452 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1453: 路径 (11, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1453 : Fin 2 → Fin 1
s₄₅ₗ1453 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1454: 路径 (11, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ1454 : Fin 2 → Fin 1
s₄₅ₗ1454 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1455: 路径 (11, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₅ₗ1455 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₅ₚ10 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1455 fzero fzero = refl
orth₄₅ₗ1455 fzero (fsuc fzero) = refl
orth₄₅ₗ1455 (fsuc fzero) fzero = refl
orth₄₅ₗ1455 (fsuc fzero) (fsuc fzero) = refl

--   叶 1456: 路径 (11, 11), 选格 [0, 1], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₄₅ₗ1456 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₅ₚ11 c k) ⊗ (ω₄₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ1456 fzero fzero = refl
orth₄₅ₗ1456 fzero (fsuc fzero) = refl
orth₄₅ₗ1456 (fsuc fzero) fzero = refl
orth₄₅ₗ1456 (fsuc fzero) (fsuc fzero) = refl

sub₄₅k₁t₀ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))
sub₄₅k₁t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₄₅ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₅ₗ1456 10 hyp₄₅ₚ11 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₄₅ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₅ₗ1455 10 hyp₄₅ₚ10 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1454 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1453 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1452 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₄₅ₗ1451 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1451 9 hyp₄₅ₗ1451 ≤-refl
                 , leaf 1 3 A₄₅ₗ1450 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1450 9 hyp₄₅ₗ1450 ≤-refl
                 , leaf 1 3 A₄₅ₗ1449 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1449 9 hyp₄₅ₗ1449 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1448 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1447 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1446 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1445 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1444 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1443 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ1442 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1442 9 hyp₄₅ₗ1442 ≤-refl
              , leaf 1 3 A₄₅ₗ1441 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1441 9 hyp₄₅ₗ1441 ≤-refl
              , leaf 1 3 A₄₅ₗ1440 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1440 9 hyp₄₅ₗ1440 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1439 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1438 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1437 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1436 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1435 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1434 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1433 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ1432 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1432 9 hyp₄₅ₗ1432 ≤-refl
              , leaf 1 3 A₄₅ₗ1431 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1431 9 hyp₄₅ₗ1431 ≤-refl
              , leaf 1 3 A₄₅ₗ1430 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1430 9 hyp₄₅ₗ1430 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1429 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1428 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1425 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1424 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1423 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1423 9 hyp₄₅ₗ1423 ≤-refl
              , leaf 1 3 A₄₅ₗ1422 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1422 9 hyp₄₅ₗ1422 ≤-refl
              , leaf 1 3 A₄₅ₗ1421 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1421 9 hyp₄₅ₗ1421 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1420 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1419 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1418 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1417 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1415 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1414 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1414 9 hyp₄₅ₗ1414 ≤-refl
           , leaf 1 3 A₄₅ₗ1413 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1413 9 hyp₄₅ₗ1413 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1412 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1411 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1409 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1408 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1406 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1405 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ1404 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1404 9 hyp₄₅ₗ1404 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1403 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1403 9 hyp₄₅ₗ1403 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₄₅ₗ1402 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1402 9 hyp₄₅ₗ1402 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1401 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1400 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1398 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1397 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1395 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1394 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1393 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1392 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1390 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1389 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1389 9 hyp₄₅ₗ1389 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1388 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1387 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1386 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1384 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1382 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1381 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1379 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1377 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1376 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1376 9 hyp₄₅ₗ1376 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1375 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1375 9 hyp₄₅ₗ1375 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1374 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1374 9 hyp₄₅ₗ1374 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1373 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1372 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1369 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1367 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1366 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1363 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1362 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1361 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1361 9 hyp₄₅ₗ1361 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1360 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1359 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1357 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1356 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1355 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1354 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1353 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1349 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1348 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₄₅ₗ1347 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1347 9 hyp₄₅ₗ1347 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1346 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1346 9 hyp₄₅ₗ1346 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1345 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1345 9 hyp₄₅ₗ1345 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1344 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1343 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1342 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1338 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1337 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1336 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1332 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1332 9 hyp₄₅ₗ1332 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1331 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1330 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1327 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1325 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1324 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1321 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1320 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1319 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1319 9 hyp₄₅ₗ1319 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1318 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1318 9 hyp₄₅ₗ1318 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1317 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1317 9 hyp₄₅ₗ1317 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1316 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1315 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1313 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1310 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1309 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1308 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1307 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1304 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1304 9 hyp₄₅ₗ1304 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1303 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1302 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1299 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1298 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1297 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1296 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1291 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1291 9 hyp₄₅ₗ1291 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1290 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1290 9 hyp₄₅ₗ1290 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1289 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1288 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1283 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1282 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1281 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1279 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1277 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1277 9 hyp₄₅ₗ1277 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1276 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1275 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1272 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1270 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1269 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1267 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1264 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1263 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1262 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ1261 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1261 9 hyp₄₅ₗ1261 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1260 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1260 9 hyp₄₅ₗ1260 ≤-refl
                 , leaf 1 3 A₄₅ₗ1259 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1259 9 hyp₄₅ₗ1259 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1258 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1257 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1256 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1255 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1254 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1253 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ1252 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1252 9 hyp₄₅ₗ1252 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1251 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1250 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1249 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1248 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1247 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1246 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1245 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1245 9 hyp₄₅ₗ1245 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1244 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1244 9 hyp₄₅ₗ1244 ≤-refl
                 , leaf 1 3 A₄₅ₗ1243 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1243 9 hyp₄₅ₗ1243 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1242 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1241 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1240 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₄₅ₗ1236 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1236 9 hyp₄₅ₗ1236 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1235 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1234 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1233 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1229 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1229 9 hyp₄₅ₗ1229 ≤-refl
              , leaf 1 3 A₄₅ₗ1228 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1228 9 hyp₄₅ₗ1228 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1227 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1226 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1221 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1221 9 hyp₄₅ₗ1221 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1220 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1219 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1218 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1217 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1216 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1214 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₄₅ₗ1213 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1213 9 hyp₄₅ₗ1213 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1212 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1212 9 hyp₄₅ₗ1212 ≤-refl
              , leaf 1 3 A₄₅ₗ1211 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1211 9 hyp₄₅ₗ1211 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1210 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1209 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1207 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1206 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1205 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1204 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1204 9 hyp₄₅ₗ1204 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1203 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1202 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1197 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1197 9 hyp₄₅ₗ1197 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1196 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1196 9 hyp₄₅ₗ1196 ≤-refl
              , leaf 1 3 A₄₅ₗ1195 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1195 9 hyp₄₅ₗ1195 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1194 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1193 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1192 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1191 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ1188 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1188 9 hyp₄₅ₗ1188 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1187 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1186 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1185 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1181 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1181 9 hyp₄₅ₗ1181 ≤-refl
           , leaf 1 3 A₄₅ₗ1180 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1180 9 hyp₄₅ₗ1180 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1179 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1178 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₄₅ₗ1173 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1173 9 hyp₄₅ₗ1173 ≤-refl
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1172 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1171 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1166 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1165 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₄₅ₗ1164 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1164 9 hyp₄₅ₗ1164 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1163 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1163 9 hyp₄₅ₗ1163 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1162 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1162 9 hyp₄₅ₗ1162 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1161 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1160 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1156 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1155 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1154 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1152 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1149 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1149 9 hyp₄₅ₗ1149 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1148 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1147 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1145 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1142 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1141 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1136 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1136 9 hyp₄₅ₗ1136 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₄₅ₗ1134 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1134 9 hyp₄₅ₗ1134 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1133 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1132 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 6 A₄₅ₗ1131 (M₄₅ₗ1131) (M₄₅ₗ1131-inj) orth₄₅ₗ1131 6 hyp₄₅ₗ1131 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1128 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1127 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₄₅ₗ1126 (M₄₅ₗ1126) (M₄₅ₗ1126-inj) orth₄₅ₗ1126 6 hyp₄₅ₗ1126 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1123 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1123 9 hyp₄₅ₗ1123 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1122 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1121 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1116 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1115 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1110 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1110 9 hyp₄₅ₗ1110 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1109 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1108 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1106 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1103 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1102 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1099 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1098 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1097 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1096 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1096 9 hyp₄₅ₗ1096 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1095 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1094 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₄₅ₗ1093 (M₄₅ₗ1093) (M₄₅ₗ1093-inj) orth₄₅ₗ1093 6 hyp₄₅ₗ1093 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1092 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1091 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1090 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1089 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 6 A₄₅ₗ1088 (M₄₅ₗ1088) (M₄₅ₗ1088-inj) orth₄₅ₗ1088 6 hyp₄₅ₗ1088 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1087 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1086 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1085 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1085 9 hyp₄₅ₗ1085 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1084 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1083 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1082 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1081 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1080 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1079 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1078 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1077 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1076 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1075 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1074 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1073 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1072 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1072 9 hyp₄₅ₗ1072 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1071 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1070 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1069 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1068 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1067 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1066 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1065 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1064 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1063 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1062 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1061 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1060 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ1059 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , leaf 1 3 A₄₅ₗ1058 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1058 9 hyp₄₅ₗ1058 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1057 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1057 9 hyp₄₅ₗ1057 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1056 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1056 9 hyp₄₅ₗ1056 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1055 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1054 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1053 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1052 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1051 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1050 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1049 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1048 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1047 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1046 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1045 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1044 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1043 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1043 9 hyp₄₅ₗ1043 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1042 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1041 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1040 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1039 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1038 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1037 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1036 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1035 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1034 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1033 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1032 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1031 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ1030 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1030 9 hyp₄₅ₗ1030 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1029 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ1028 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1028 9 hyp₄₅ₗ1028 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1027 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1026 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1025 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1024 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1023 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1022 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1021 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1020 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1019 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1018 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1017 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1016 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ1015 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1015 9 hyp₄₅ₗ1015 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1014 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1013 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1012 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1011 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1010 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1009 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1008 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1007 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1006 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1005 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1004 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1003 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ1002 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ1002 9 hyp₄₅ₗ1002 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1001 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ1000 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ999 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ998 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ997 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ996 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ995 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ994 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ993 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ992 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ991 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ990 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ989 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ988 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ988 9 hyp₄₅ₗ988 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ987 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ986 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ985 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ984 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ983 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ982 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ981 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ980 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ979 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ978 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ977 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ976 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ975 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ975 9 hyp₄₅ₗ975 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ974 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ973 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ972 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ971 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ970 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ969 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ968 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ967 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ966 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ965 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ964 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ963 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ962 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ962 9 hyp₄₅ₗ962 ≤-refl
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ961 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ960 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ959 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ958 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ957 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ956 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ955 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ954 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ953 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ952 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ951 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ950 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

