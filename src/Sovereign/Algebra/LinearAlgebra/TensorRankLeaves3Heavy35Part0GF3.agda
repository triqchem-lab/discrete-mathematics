{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35Part0GF3
-- M55 重条目分册 35 的树的第 0 部分（762 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy35DataGF3; 主模块 TensorRankLeaves3Heavy35GF3 把各部分接回去并给出 V₃₅-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35Part0GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₁; V₁₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3

--------------------------------------------------------------------------------
-- 树的第 0 部分: 762 片叶子, 10 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (0), 1 片叶子
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ0 : Fin 3 → Fin 1
s₃₅ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₅k₀t₀ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ fzero) (suc zero)
sub₃₅k₀t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
       )
    )

-- 子树 1: 路径 (1), 3 片叶子
--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ1 : Fin 3 → Fin 1
s₃₅ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ2 : Fin 3 → Fin 1
s₃₅ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (1, 1, 1), 选格 [0, 1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ3 : Fin 3 → Fin 1
s₃₅ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₅k₀t₁ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc fzero)) (suc (suc zero))
sub₃₅k₀t₁ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 2: 路径 (2), 5 片叶子
--   叶 4: 路径 (2, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ4 : Fin 3 → Fin 1
s₃₅ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 5: 路径 (2, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ5 : Fin 3 → Fin 1
s₃₅ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 6: 路径 (2, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ6 : Fin 3 → Fin 1
s₃₅ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 7: 路径 (2, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ7 : Fin 3 → Fin 1
s₃₅ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ8 : Fin 2 → Fin 1
s₃₅ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₂ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc fzero))) (suc (suc (suc zero)))
sub₃₅k₀t₂ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 3: 路径 (3), 10 片叶子
--   叶 9: 路径 (3, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ9 : Fin 3 → Fin 1
s₃₅ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 10: 路径 (3, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ10 : Fin 3 → Fin 1
s₃₅ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 11: 路径 (3, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ11 : Fin 3 → Fin 1
s₃₅ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 12: 路径 (3, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ12 : Fin 3 → Fin 1
s₃₅ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 13: 路径 (3, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ13 : Fin 3 → Fin 1
s₃₅ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 14: 路径 (3, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ14 : Fin 3 → Fin 1
s₃₅ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (3, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ15 : Fin 3 → Fin 1
s₃₅ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 16: 路径 (3, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ16 : Fin 3 → Fin 1
s₃₅ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 17: 路径 (3, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ17 : Fin 2 → Fin 1
s₃₅ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (3, 3), 选格 [0, 1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ18 : Fin 2 → Fin 1
s₃₅ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₃ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc fzero)))) (suc (suc (suc (suc zero))))
sub₃₅k₀t₃ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 4: 路径 (4), 20 片叶子
--   叶 19: 路径 (4, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ19 : Fin 3 → Fin 1
s₃₅ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (4, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ20 : Fin 3 → Fin 1
s₃₅ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 21: 路径 (4, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ21 : Fin 3 → Fin 1
s₃₅ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 22: 路径 (4, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ22 : Fin 3 → Fin 1
s₃₅ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 23: 路径 (4, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ23 : Fin 3 → Fin 1
s₃₅ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 24: 路径 (4, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ24 : Fin 3 → Fin 1
s₃₅ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 25: 路径 (4, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ25 : Fin 3 → Fin 1
s₃₅ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 26: 路径 (4, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ26 : Fin 3 → Fin 1
s₃₅ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 27: 路径 (4, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ27 : Fin 2 → Fin 1
s₃₅ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 28: 路径 (4, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ28 : Fin 3 → Fin 1
s₃₅ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 29: 路径 (4, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ29 : Fin 3 → Fin 1
s₃₅ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 30: 路径 (4, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ30 : Fin 3 → Fin 1
s₃₅ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (4, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ31 : Fin 3 → Fin 1
s₃₅ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 32: 路径 (4, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ32 : Fin 3 → Fin 1
s₃₅ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (4, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ33 : Fin 3 → Fin 1
s₃₅ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 34: 路径 (4, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ34 : Fin 3 → Fin 1
s₃₅ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 35: 路径 (4, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ35 : Fin 3 → Fin 1
s₃₅ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 36: 路径 (4, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ36 : Fin 2 → Fin 1
s₃₅ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (4, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ37 : Fin 2 → Fin 1
s₃₅ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ38 : Fin 2 → Fin 1
s₃₅ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₄ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (suc (suc (suc (suc (suc zero)))))
sub₃₅k₀t₄ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 5: 路径 (5), 40 片叶子
--   叶 39: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ39 : Fin 3 → Fin 1
s₃₅ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (5, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ40 : Fin 3 → Fin 1
s₃₅ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 41: 路径 (5, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ41 : Fin 3 → Fin 1
s₃₅ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 42: 路径 (5, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ42 : Fin 3 → Fin 1
s₃₅ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (5, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ43 : Fin 3 → Fin 1
s₃₅ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 44: 路径 (5, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ44 : Fin 3 → Fin 1
s₃₅ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 45: 路径 (5, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ45 : Fin 3 → Fin 1
s₃₅ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 46: 路径 (5, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ46 : Fin 3 → Fin 1
s₃₅ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 47: 路径 (5, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ47 : Fin 2 → Fin 1
s₃₅ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (5, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ48 : Fin 3 → Fin 1
s₃₅ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 49: 路径 (5, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ49 : Fin 3 → Fin 1
s₃₅ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 50: 路径 (5, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ50 : Fin 3 → Fin 1
s₃₅ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 51: 路径 (5, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ51 : Fin 3 → Fin 1
s₃₅ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 52: 路径 (5, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ52 : Fin 3 → Fin 1
s₃₅ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 53: 路径 (5, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ53 : Fin 3 → Fin 1
s₃₅ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 54: 路径 (5, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ54 : Fin 3 → Fin 1
s₃₅ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 55: 路径 (5, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ55 : Fin 3 → Fin 1
s₃₅ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 56: 路径 (5, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ56 : Fin 2 → Fin 1
s₃₅ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 57: 路径 (5, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ57 : Fin 2 → Fin 1
s₃₅ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (5, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ58 : Fin 3 → Fin 1
s₃₅ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 59: 路径 (5, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ59 : Fin 3 → Fin 1
s₃₅ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 60: 路径 (5, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ60 : Fin 3 → Fin 1
s₃₅ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 61: 路径 (5, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ61 : Fin 3 → Fin 1
s₃₅ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 62: 路径 (5, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ62 : Fin 3 → Fin 1
s₃₅ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 63: 路径 (5, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ63 : Fin 3 → Fin 1
s₃₅ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 64: 路径 (5, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ64 : Fin 3 → Fin 1
s₃₅ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 65: 路径 (5, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ65 : Fin 3 → Fin 1
s₃₅ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 66: 路径 (5, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ66 : Fin 2 → Fin 1
s₃₅ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (5, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ67 : Fin 3 → Fin 1
s₃₅ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 68: 路径 (5, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ68 : Fin 3 → Fin 1
s₃₅ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 69: 路径 (5, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ69 : Fin 3 → Fin 1
s₃₅ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 70: 路径 (5, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ70 : Fin 3 → Fin 1
s₃₅ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (5, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ71 : Fin 3 → Fin 1
s₃₅ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 72: 路径 (5, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ72 : Fin 3 → Fin 1
s₃₅ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 73: 路径 (5, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ73 : Fin 3 → Fin 1
s₃₅ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 74: 路径 (5, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ74 : Fin 3 → Fin 1
s₃₅ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 75: 路径 (5, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ75 : Fin 2 → Fin 1
s₃₅ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (5, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ76 : Fin 2 → Fin 1
s₃₅ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ77 : Fin 2 → Fin 1
s₃₅ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ78 : Fin 2 → Fin 1
s₃₅ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₅ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (suc (suc (suc (suc (suc (suc zero))))))
sub₃₅k₀t₅ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 6: 路径 (6), 80 片叶子
--   叶 79: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ79 : Fin 3 → Fin 1
s₃₅ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (6, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ80 : Fin 3 → Fin 1
s₃₅ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 81: 路径 (6, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ81 : Fin 3 → Fin 1
s₃₅ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 82: 路径 (6, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ82 : Fin 3 → Fin 1
s₃₅ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 83: 路径 (6, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ83 : Fin 3 → Fin 1
s₃₅ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 84: 路径 (6, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ84 : Fin 3 → Fin 1
s₃₅ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 85: 路径 (6, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ85 : Fin 3 → Fin 1
s₃₅ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 86: 路径 (6, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ86 : Fin 3 → Fin 1
s₃₅ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 87: 路径 (6, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ87 : Fin 2 → Fin 1
s₃₅ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (6, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ88 : Fin 3 → Fin 1
s₃₅ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (6, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ89 : Fin 3 → Fin 1
s₃₅ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (6, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ90 : Fin 3 → Fin 1
s₃₅ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 91: 路径 (6, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ91 : Fin 3 → Fin 1
s₃₅ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 92: 路径 (6, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ92 : Fin 3 → Fin 1
s₃₅ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 93: 路径 (6, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ93 : Fin 3 → Fin 1
s₃₅ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 94: 路径 (6, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ94 : Fin 3 → Fin 1
s₃₅ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 95: 路径 (6, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ95 : Fin 3 → Fin 1
s₃₅ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (6, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ96 : Fin 2 → Fin 1
s₃₅ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (6, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ97 : Fin 2 → Fin 1
s₃₅ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 98: 路径 (6, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ98 : Fin 3 → Fin 1
s₃₅ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 99: 路径 (6, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ99 : Fin 3 → Fin 1
s₃₅ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 100: 路径 (6, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ100 : Fin 3 → Fin 1
s₃₅ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 101: 路径 (6, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ101 : Fin 3 → Fin 1
s₃₅ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 102: 路径 (6, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ102 : Fin 3 → Fin 1
s₃₅ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (6, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ103 : Fin 3 → Fin 1
s₃₅ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 104: 路径 (6, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ104 : Fin 3 → Fin 1
s₃₅ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (6, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ105 : Fin 3 → Fin 1
s₃₅ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (6, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ106 : Fin 2 → Fin 1
s₃₅ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 107: 路径 (6, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ107 : Fin 3 → Fin 1
s₃₅ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 108: 路径 (6, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ108 : Fin 3 → Fin 1
s₃₅ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 109: 路径 (6, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ109 : Fin 3 → Fin 1
s₃₅ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 110: 路径 (6, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ110 : Fin 3 → Fin 1
s₃₅ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 111: 路径 (6, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ111 : Fin 3 → Fin 1
s₃₅ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 112: 路径 (6, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ112 : Fin 3 → Fin 1
s₃₅ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 113: 路径 (6, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ113 : Fin 3 → Fin 1
s₃₅ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 114: 路径 (6, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ114 : Fin 3 → Fin 1
s₃₅ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (6, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ115 : Fin 2 → Fin 1
s₃₅ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 116: 路径 (6, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ116 : Fin 2 → Fin 1
s₃₅ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 117: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ117 : Fin 2 → Fin 1
s₃₅ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ118 : Fin 3 → Fin 1
s₃₅ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 119: 路径 (6, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ119 : Fin 3 → Fin 1
s₃₅ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (6, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ120 : Fin 3 → Fin 1
s₃₅ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 121: 路径 (6, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ121 : Fin 3 → Fin 1
s₃₅ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 122: 路径 (6, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ122 : Fin 3 → Fin 1
s₃₅ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 123: 路径 (6, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ123 : Fin 3 → Fin 1
s₃₅ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 124: 路径 (6, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ124 : Fin 3 → Fin 1
s₃₅ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 125: 路径 (6, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ125 : Fin 3 → Fin 1
s₃₅ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 126: 路径 (6, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ126 : Fin 2 → Fin 1
s₃₅ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (6, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ127 : Fin 3 → Fin 1
s₃₅ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 128: 路径 (6, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ128 : Fin 3 → Fin 1
s₃₅ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 129: 路径 (6, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ129 : Fin 3 → Fin 1
s₃₅ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 130: 路径 (6, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ130 : Fin 3 → Fin 1
s₃₅ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 131: 路径 (6, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ131 : Fin 3 → Fin 1
s₃₅ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 132: 路径 (6, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ132 : Fin 3 → Fin 1
s₃₅ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 133: 路径 (6, 5, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ133 : Fin 3 → Fin 1
s₃₅ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 134: 路径 (6, 5, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ134 : Fin 3 → Fin 1
s₃₅ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 135: 路径 (6, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ135 : Fin 2 → Fin 1
s₃₅ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (6, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ136 : Fin 2 → Fin 1
s₃₅ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (6, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ137 : Fin 3 → Fin 1
s₃₅ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 138: 路径 (6, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ138 : Fin 3 → Fin 1
s₃₅ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 139: 路径 (6, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ139 : Fin 3 → Fin 1
s₃₅ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 140: 路径 (6, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ140 : Fin 3 → Fin 1
s₃₅ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 141: 路径 (6, 5, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ141 : Fin 3 → Fin 1
s₃₅ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 142: 路径 (6, 5, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ142 : Fin 3 → Fin 1
s₃₅ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 143: 路径 (6, 5, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ143 : Fin 3 → Fin 1
s₃₅ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 144: 路径 (6, 5, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ144 : Fin 3 → Fin 1
s₃₅ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (6, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ145 : Fin 2 → Fin 1
s₃₅ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (6, 5, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ146 : Fin 3 → Fin 1
s₃₅ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 147: 路径 (6, 5, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ147 : Fin 3 → Fin 1
s₃₅ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (6, 5, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ148 : Fin 3 → Fin 1
s₃₅ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 149: 路径 (6, 5, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ149 : Fin 3 → Fin 1
s₃₅ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 150: 路径 (6, 5, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ150 : Fin 3 → Fin 1
s₃₅ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 151: 路径 (6, 5, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ151 : Fin 3 → Fin 1
s₃₅ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 152: 路径 (6, 5, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ152 : Fin 3 → Fin 1
s₃₅ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 153: 路径 (6, 5, 4, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ153 : Fin 3 → Fin 1
s₃₅ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 154: 路径 (6, 5, 4, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ154 : Fin 2 → Fin 1
s₃₅ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (6, 5, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ155 : Fin 2 → Fin 1
s₃₅ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ156 : Fin 2 → Fin 1
s₃₅ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 157: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ157 : Fin 2 → Fin 1
s₃₅ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 158: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ158 : Fin 2 → Fin 1
s₃₅ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₆ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (suc (suc (suc (suc (suc (suc (suc zero)))))))
sub₃₅k₀t₆ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 7: 路径 (7), 100 片叶子
--   叶 159: 路径 (7, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ159 : Fin 3 → Fin 1
s₃₅ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 160: 路径 (7, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ160 : Fin 3 → Fin 1
s₃₅ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 161: 路径 (7, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ161 : Fin 3 → Fin 1
s₃₅ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 162: 路径 (7, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ162 : Fin 3 → Fin 1
s₃₅ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 163: 路径 (7, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ163 : Fin 3 → Fin 1
s₃₅ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 164: 路径 (7, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ164 : Fin 3 → Fin 1
s₃₅ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 165: 路径 (7, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ165 : Fin 3 → Fin 1
s₃₅ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 166: 路径 (7, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ166 : Fin 3 → Fin 1
s₃₅ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 167: 路径 (7, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ167 : Fin 2 → Fin 1
s₃₅ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (7, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ168 : Fin 3 → Fin 1
s₃₅ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 169: 路径 (7, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ169 : Fin 3 → Fin 1
s₃₅ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 170: 路径 (7, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ170 : Fin 3 → Fin 1
s₃₅ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 171: 路径 (7, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ171 : Fin 3 → Fin 1
s₃₅ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 172: 路径 (7, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ172 : Fin 3 → Fin 1
s₃₅ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 173: 路径 (7, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ173 : Fin 3 → Fin 1
s₃₅ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 174: 路径 (7, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ174 : Fin 3 → Fin 1
s₃₅ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 175: 路径 (7, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ175 : Fin 3 → Fin 1
s₃₅ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 176: 路径 (7, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ176 : Fin 2 → Fin 1
s₃₅ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 177: 路径 (7, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ177 : Fin 2 → Fin 1
s₃₅ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 178: 路径 (7, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ178 : Fin 3 → Fin 1
s₃₅ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 179: 路径 (7, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ179 : Fin 3 → Fin 1
s₃₅ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 180: 路径 (7, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ180 : Fin 3 → Fin 1
s₃₅ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 181: 路径 (7, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ181 : Fin 3 → Fin 1
s₃₅ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 182: 路径 (7, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ182 : Fin 3 → Fin 1
s₃₅ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (7, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ183 : Fin 3 → Fin 1
s₃₅ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 184: 路径 (7, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ184 : Fin 3 → Fin 1
s₃₅ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 185: 路径 (7, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ185 : Fin 3 → Fin 1
s₃₅ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 186: 路径 (7, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ186 : Fin 2 → Fin 1
s₃₅ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (7, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ187 : Fin 3 → Fin 1
s₃₅ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (7, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ188 : Fin 3 → Fin 1
s₃₅ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 189: 路径 (7, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ189 : Fin 3 → Fin 1
s₃₅ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 190: 路径 (7, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ190 : Fin 3 → Fin 1
s₃₅ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 191: 路径 (7, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ191 : Fin 3 → Fin 1
s₃₅ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 192: 路径 (7, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ192 : Fin 3 → Fin 1
s₃₅ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 193: 路径 (7, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ193 : Fin 3 → Fin 1
s₃₅ₗ193 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 194: 路径 (7, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ194 : Fin 3 → Fin 1
s₃₅ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (7, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ195 : Fin 2 → Fin 1
s₃₅ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (7, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ196 : Fin 2 → Fin 1
s₃₅ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (7, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ197 : Fin 2 → Fin 1
s₃₅ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (7, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ198 : Fin 3 → Fin 1
s₃₅ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 199: 路径 (7, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ199 : Fin 3 → Fin 1
s₃₅ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 200: 路径 (7, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ200 : Fin 3 → Fin 1
s₃₅ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 201: 路径 (7, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ201 : Fin 3 → Fin 1
s₃₅ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (7, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ202 : Fin 3 → Fin 1
s₃₅ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 203: 路径 (7, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ203 : Fin 3 → Fin 1
s₃₅ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 204: 路径 (7, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ204 : Fin 3 → Fin 1
s₃₅ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 205: 路径 (7, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ205 : Fin 3 → Fin 1
s₃₅ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 206: 路径 (7, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ206 : Fin 2 → Fin 1
s₃₅ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (7, 5, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ207 : Fin 1 → Fin 3 → Trit
A₃₅ₗ207 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ207 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ207 c k) ⊗ (ω₃₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ207 fzero fzero = refl
orth₃₅ₗ207 fzero (fsuc fzero) = refl
orth₃₅ₗ207 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ207 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ207 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ207 = line-bound≡ B₃₅ A₃₅ₗ207 9 refl

--   叶 208: 路径 (7, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ208 : Fin 3 → Fin 1
s₃₅ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 209: 路径 (7, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ209 : Fin 3 → Fin 1
s₃₅ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 210: 路径 (7, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ210 : Fin 3 → Fin 1
s₃₅ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 211: 路径 (7, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ211 : Fin 3 → Fin 1
s₃₅ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 212: 路径 (7, 5, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ212 : Fin 3 → Fin 1
s₃₅ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 213: 路径 (7, 5, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ213 : Fin 3 → Fin 1
s₃₅ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 214: 路径 (7, 5, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ214 : Fin 3 → Fin 1
s₃₅ₗ214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 215: 路径 (7, 5, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ215 : Fin 3 → Fin 1
s₃₅ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 216: 路径 (7, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ216 : Fin 2 → Fin 1
s₃₅ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (7, 5, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ217 : Fin 1 → Fin 3 → Trit
A₃₅ₗ217 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ217 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ217 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ217 fzero fzero = refl
orth₃₅ₗ217 fzero (fsuc fzero) = refl
orth₃₅ₗ217 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ217 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ217 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ217 = line-bound≡ B₃₅ A₃₅ₗ217 9 refl

--   叶 218: 路径 (7, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ218 : Fin 2 → Fin 1
s₃₅ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (7, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ219 : Fin 2 → Fin 1
s₃₅ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (7, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ220 : Fin 3 → Fin 1
s₃₅ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 221: 路径 (7, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ221 : Fin 3 → Fin 1
s₃₅ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 222: 路径 (7, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ222 : Fin 3 → Fin 1
s₃₅ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 223: 路径 (7, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ223 : Fin 3 → Fin 1
s₃₅ₗ223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 224: 路径 (7, 6, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ224 : Fin 1 → Fin 3 → Trit
A₃₅ₗ224 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ224 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ224 c k) ⊗ (ω₃₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ224 fzero fzero = refl
orth₃₅ₗ224 fzero (fsuc fzero) = refl
orth₃₅ₗ224 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ224 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ224 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ224 = line-bound≡ B₃₅ A₃₅ₗ224 9 refl

--   叶 225: 路径 (7, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ225 : Fin 3 → Fin 1
s₃₅ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 226: 路径 (7, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ226 : Fin 3 → Fin 1
s₃₅ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 227: 路径 (7, 6, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ227 : Fin 3 → Fin 1
s₃₅ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 228: 路径 (7, 6, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ228 : Fin 3 → Fin 1
s₃₅ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 229: 路径 (7, 6, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ229 : Fin 1 → Fin 3 → Trit
A₃₅ₗ229 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ229 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ229 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ229 fzero fzero = refl
orth₃₅ₗ229 fzero (fsuc fzero) = refl
orth₃₅ₗ229 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ229 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ229 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ229 = line-bound≡ B₃₅ A₃₅ₗ229 9 refl

--   叶 230: 路径 (7, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ230 : Fin 2 → Fin 1
s₃₅ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (7, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ231 : Fin 3 → Fin 1
s₃₅ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 232: 路径 (7, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ232 : Fin 3 → Fin 1
s₃₅ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 233: 路径 (7, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ233 : Fin 3 → Fin 1
s₃₅ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 234: 路径 (7, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ234 : Fin 3 → Fin 1
s₃₅ₗ234 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 235: 路径 (7, 6, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ235 : Fin 1 → Fin 3 → Trit
A₃₅ₗ235 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ235 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ235 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ235 fzero fzero = refl
orth₃₅ₗ235 fzero (fsuc fzero) = refl
orth₃₅ₗ235 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ235 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ235 = line-bound≡ B₃₅ A₃₅ₗ235 9 refl

--   叶 236: 路径 (7, 6, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ236 : Fin 3 → Fin 1
s₃₅ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 237: 路径 (7, 6, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ237 : Fin 3 → Fin 1
s₃₅ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 238: 路径 (7, 6, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ238 : Fin 3 → Fin 1
s₃₅ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 239: 路径 (7, 6, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ239 : Fin 3 → Fin 1
s₃₅ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 240: 路径 (7, 6, 4, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ240 : Fin 1 → Fin 3 → Trit
A₃₅ₗ240 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ240 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ240 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₅ₗ240 fzero fzero = refl
orth₃₅ₗ240 fzero (fsuc fzero) = refl
orth₃₅ₗ240 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ240 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ240 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ240 = line-bound≡ B₃₅ A₃₅ₗ240 9 refl

--   叶 241: 路径 (7, 6, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ241 : Fin 2 → Fin 1
s₃₅ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 242: 路径 (7, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ242 : Fin 2 → Fin 1
s₃₅ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (7, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ243 : Fin 3 → Fin 1
s₃₅ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 244: 路径 (7, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ244 : Fin 3 → Fin 1
s₃₅ₗ244 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 245: 路径 (7, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ245 : Fin 3 → Fin 1
s₃₅ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 246: 路径 (7, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ246 : Fin 3 → Fin 1
s₃₅ₗ246 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 247: 路径 (7, 6, 5, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ247 : Fin 1 → Fin 3 → Trit
A₃₅ₗ247 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ247 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ247 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ247 fzero fzero = refl
orth₃₅ₗ247 fzero (fsuc fzero) = refl
orth₃₅ₗ247 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ247 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ247 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ247 = line-bound≡ B₃₅ A₃₅ₗ247 9 refl

--   叶 248: 路径 (7, 6, 5, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ248 : Fin 1 → Fin 3 → Trit
A₃₅ₗ248 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ248 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ248 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ248 fzero fzero = refl
orth₃₅ₗ248 fzero (fsuc fzero) = refl
orth₃₅ₗ248 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ248 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ248 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ248 = line-bound≡ B₃₅ A₃₅ₗ248 9 refl

--   叶 249: 路径 (7, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ249 : Fin 3 → Fin 1
s₃₅ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 250: 路径 (7, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ250 : Fin 3 → Fin 1
s₃₅ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 251: 路径 (7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ251 : Fin 3 → Fin 1
s₃₅ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 252: 路径 (7, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ252 : Fin 3 → Fin 1
s₃₅ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 253: 路径 (7, 6, 5, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ253 : Fin 1 → Fin 3 → Trit
A₃₅ₗ253 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ253 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ253 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₅ₗ253 fzero fzero = refl
orth₃₅ₗ253 fzero (fsuc fzero) = refl
orth₃₅ₗ253 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ253 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ253 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ253 = line-bound≡ B₃₅ A₃₅ₗ253 9 refl

--   叶 254: 路径 (7, 6, 5, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ254 : Fin 1 → Fin 3 → Trit
A₃₅ₗ254 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ254 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ254 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ254 fzero fzero = refl
orth₃₅ₗ254 fzero (fsuc fzero) = refl
orth₃₅ₗ254 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ254 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ254 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ254 = line-bound≡ B₃₅ A₃₅ₗ254 9 refl

--   叶 255: 路径 (7, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ255 : Fin 2 → Fin 1
s₃₅ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 256: 路径 (7, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ256 : Fin 2 → Fin 1
s₃₅ₗ256 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 257: 路径 (7, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ257 : Fin 2 → Fin 1
s₃₅ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 258: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ258 : Fin 2 → Fin 1
s₃₅ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₇ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
sub₃₅k₀t₇ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ256 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ254 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ254 9 hyp₃₅ₗ254 ≤-refl
              , leaf 1 3 A₃₅ₗ253 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ253 9 hyp₃₅ₗ253 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ248 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ248 9 hyp₃₅ₗ248 ≤-refl
           , leaf 1 3 A₃₅ₗ247 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ247 9 hyp₃₅ₗ247 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ246 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ244 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ240 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ240 9 hyp₃₅ₗ240 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ235 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ235 9 hyp₃₅ₗ235 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ234 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ229 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ229 9 hyp₃₅ₗ229 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₅ₗ224 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ224 9 hyp₃₅ₗ224 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ217 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ217 9 hyp₃₅ₗ217 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₅ₗ207 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ207 9 hyp₃₅ₗ207 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ193 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 8: 路径 (8), 178 片叶子
--   叶 259: 路径 (8, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ259 : Fin 3 → Fin 1
s₃₅ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 260: 路径 (8, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ260 : Fin 3 → Fin 1
s₃₅ₗ260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 261: 路径 (8, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ261 : Fin 3 → Fin 1
s₃₅ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 262: 路径 (8, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ262 : Fin 3 → Fin 1
s₃₅ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 263: 路径 (8, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ263 : Fin 3 → Fin 1
s₃₅ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 264: 路径 (8, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ264 : Fin 3 → Fin 1
s₃₅ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 265: 路径 (8, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ265 : Fin 3 → Fin 1
s₃₅ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 266: 路径 (8, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ266 : Fin 3 → Fin 1
s₃₅ₗ266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 267: 路径 (8, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ267 : Fin 2 → Fin 1
s₃₅ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 268: 路径 (8, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ268 : Fin 3 → Fin 1
s₃₅ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 269: 路径 (8, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ269 : Fin 3 → Fin 1
s₃₅ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 270: 路径 (8, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ270 : Fin 3 → Fin 1
s₃₅ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 271: 路径 (8, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ271 : Fin 3 → Fin 1
s₃₅ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 272: 路径 (8, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ272 : Fin 3 → Fin 1
s₃₅ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 273: 路径 (8, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ273 : Fin 3 → Fin 1
s₃₅ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 274: 路径 (8, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ274 : Fin 3 → Fin 1
s₃₅ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 275: 路径 (8, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ275 : Fin 3 → Fin 1
s₃₅ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 276: 路径 (8, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ276 : Fin 2 → Fin 1
s₃₅ₗ276 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 277: 路径 (8, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ277 : Fin 2 → Fin 1
s₃₅ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 278: 路径 (8, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ278 : Fin 3 → Fin 1
s₃₅ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 279: 路径 (8, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ279 : Fin 3 → Fin 1
s₃₅ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 280: 路径 (8, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ280 : Fin 3 → Fin 1
s₃₅ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 281: 路径 (8, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ281 : Fin 3 → Fin 1
s₃₅ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 282: 路径 (8, 4, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ282 : Fin 1 → Fin 3 → Trit
A₃₅ₗ282 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ282 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ282 c k) ⊗ (ω₃₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ282 fzero fzero = refl
orth₃₅ₗ282 fzero (fsuc fzero) = refl
orth₃₅ₗ282 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ282 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ282 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ282 = line-bound≡ B₃₅ A₃₅ₗ282 9 refl

--   叶 283: 路径 (8, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ283 : Fin 3 → Fin 1
s₃₅ₗ283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 284: 路径 (8, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ284 : Fin 3 → Fin 1
s₃₅ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 285: 路径 (8, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ285 : Fin 3 → Fin 1
s₃₅ₗ285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 286: 路径 (8, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ286 : Fin 3 → Fin 1
s₃₅ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 287: 路径 (8, 4, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ287 : Fin 1 → Fin 3 → Trit
A₃₅ₗ287 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ287 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ287 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ287 fzero fzero = refl
orth₃₅ₗ287 fzero (fsuc fzero) = refl
orth₃₅ₗ287 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ287 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ287 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ287 = line-bound≡ B₃₅ A₃₅ₗ287 9 refl

--   叶 288: 路径 (8, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ288 : Fin 2 → Fin 1
s₃₅ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 289: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ289 : Fin 2 → Fin 1
s₃₅ₗ289 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 290: 路径 (8, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ290 : Fin 3 → Fin 1
s₃₅ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 291: 路径 (8, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ291 : Fin 3 → Fin 1
s₃₅ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 292: 路径 (8, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ292 : Fin 3 → Fin 1
s₃₅ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 293: 路径 (8, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ293 : Fin 3 → Fin 1
s₃₅ₗ293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 294: 路径 (8, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ294 : Fin 3 → Fin 1
s₃₅ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 295: 路径 (8, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ295 : Fin 3 → Fin 1
s₃₅ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 296: 路径 (8, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ296 : Fin 3 → Fin 1
s₃₅ₗ296 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 297: 路径 (8, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ297 : Fin 3 → Fin 1
s₃₅ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 298: 路径 (8, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ298 : Fin 2 → Fin 1
s₃₅ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (8, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ299 : Fin 3 → Fin 1
s₃₅ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 300: 路径 (8, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ300 : Fin 3 → Fin 1
s₃₅ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 301: 路径 (8, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ301 : Fin 3 → Fin 1
s₃₅ₗ301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 302: 路径 (8, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ302 : Fin 3 → Fin 1
s₃₅ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 303: 路径 (8, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ303 : Fin 3 → Fin 1
s₃₅ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 304: 路径 (8, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ304 : Fin 3 → Fin 1
s₃₅ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 305: 路径 (8, 5, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ305 : Fin 3 → Fin 1
s₃₅ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 306: 路径 (8, 5, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ306 : Fin 3 → Fin 1
s₃₅ₗ306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 307: 路径 (8, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ307 : Fin 2 → Fin 1
s₃₅ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 308: 路径 (8, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ308 : Fin 2 → Fin 1
s₃₅ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 309: 路径 (8, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ309 : Fin 3 → Fin 1
s₃₅ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 310: 路径 (8, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ310 : Fin 3 → Fin 1
s₃₅ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 311: 路径 (8, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ311 : Fin 3 → Fin 1
s₃₅ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 312: 路径 (8, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ312 : Fin 3 → Fin 1
s₃₅ₗ312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 313: 路径 (8, 5, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ313 : Fin 1 → Fin 3 → Trit
A₃₅ₗ313 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ313 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ313 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ313 fzero fzero = refl
orth₃₅ₗ313 fzero (fsuc fzero) = refl
orth₃₅ₗ313 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ313 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ313 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ313 = line-bound≡ B₃₅ A₃₅ₗ313 9 refl

--   叶 314: 路径 (8, 5, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ314 : Fin 3 → Fin 1
s₃₅ₗ314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 315: 路径 (8, 5, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ315 : Fin 3 → Fin 1
s₃₅ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 316: 路径 (8, 5, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ316 : Fin 3 → Fin 1
s₃₅ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 317: 路径 (8, 5, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ317 : Fin 3 → Fin 1
s₃₅ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 318: 路径 (8, 5, 4, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ318 : Fin 1 → Fin 3 → Trit
A₃₅ₗ318 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ318 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ318 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ318 fzero fzero = refl
orth₃₅ₗ318 fzero (fsuc fzero) = refl
orth₃₅ₗ318 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ318 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ318 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ318 = line-bound≡ B₃₅ A₃₅ₗ318 9 refl

--   叶 319: 路径 (8, 5, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ319 : Fin 2 → Fin 1
s₃₅ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 320: 路径 (8, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ320 : Fin 2 → Fin 1
s₃₅ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 321: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ321 : Fin 2 → Fin 1
s₃₅ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 322: 路径 (8, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ322 : Fin 3 → Fin 1
s₃₅ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 323: 路径 (8, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ323 : Fin 3 → Fin 1
s₃₅ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 324: 路径 (8, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ324 : Fin 3 → Fin 1
s₃₅ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 325: 路径 (8, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ325 : Fin 3 → Fin 1
s₃₅ₗ325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 326: 路径 (8, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ326 : Fin 3 → Fin 1
s₃₅ₗ326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 327: 路径 (8, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ327 : Fin 3 → Fin 1
s₃₅ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 328: 路径 (8, 6, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ328 : Fin 3 → Fin 1
s₃₅ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 329: 路径 (8, 6, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ329 : Fin 3 → Fin 1
s₃₅ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 330: 路径 (8, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ330 : Fin 2 → Fin 1
s₃₅ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 331: 路径 (8, 6, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ331 : Fin 1 → Fin 3 → Trit
A₃₅ₗ331 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ331 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ331 c k) ⊗ (ω₃₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ331 fzero fzero = refl
orth₃₅ₗ331 fzero (fsuc fzero) = refl
orth₃₅ₗ331 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ331 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ331 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ331 = line-bound≡ B₃₅ A₃₅ₗ331 9 refl

--   叶 332: 路径 (8, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ332 : Fin 3 → Fin 1
s₃₅ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 333: 路径 (8, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ333 : Fin 3 → Fin 1
s₃₅ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 334: 路径 (8, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ334 : Fin 3 → Fin 1
s₃₅ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 335: 路径 (8, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ335 : Fin 3 → Fin 1
s₃₅ₗ335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 336: 路径 (8, 6, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ336 : Fin 1 → Fin 3 → Trit
A₃₅ₗ336 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ336 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ336 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ336 fzero fzero = refl
orth₃₅ₗ336 fzero (fsuc fzero) = refl
orth₃₅ₗ336 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ336 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ336 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ336 = line-bound≡ B₃₅ A₃₅ₗ336 9 refl

--   叶 337: 路径 (8, 6, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ337 : Fin 1 → Fin 3 → Trit
A₃₅ₗ337 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ337 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ337 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ337 fzero fzero = refl
orth₃₅ₗ337 fzero (fsuc fzero) = refl
orth₃₅ₗ337 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ337 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ337 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ337 = line-bound≡ B₃₅ A₃₅ₗ337 9 refl

--   叶 338: 路径 (8, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ338 : Fin 2 → Fin 1
s₃₅ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 339: 路径 (8, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ339 : Fin 3 → Fin 1
s₃₅ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 340: 路径 (8, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ340 : Fin 3 → Fin 1
s₃₅ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 341: 路径 (8, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ341 : Fin 3 → Fin 1
s₃₅ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 342: 路径 (8, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ342 : Fin 3 → Fin 1
s₃₅ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 343: 路径 (8, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ343 : Fin 3 → Fin 1
s₃₅ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 344: 路径 (8, 6, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ344 : Fin 3 → Fin 1
s₃₅ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 345: 路径 (8, 6, 5, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ345 : Fin 3 → Fin 1
s₃₅ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 346: 路径 (8, 6, 5, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ346 : Fin 3 → Fin 1
s₃₅ₗ346 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 347: 路径 (8, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ347 : Fin 2 → Fin 1
s₃₅ₗ347 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 348: 路径 (8, 6, 5, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ348 : Fin 1 → Fin 3 → Trit
A₃₅ₗ348 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ348 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ348 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ348 fzero fzero = refl
orth₃₅ₗ348 fzero (fsuc fzero) = refl
orth₃₅ₗ348 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ348 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ348 = line-bound≡ B₃₅ A₃₅ₗ348 9 refl

--   叶 349: 路径 (8, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ349 : Fin 3 → Fin 1
s₃₅ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 350: 路径 (8, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ350 : Fin 3 → Fin 1
s₃₅ₗ350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 351: 路径 (8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ351 : Fin 3 → Fin 1
s₃₅ₗ351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 352: 路径 (8, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ352 : Fin 3 → Fin 1
s₃₅ₗ352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 353: 路径 (8, 6, 5, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ353 : Fin 1 → Fin 3 → Trit
A₃₅ₗ353 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ353 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ353 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ353 fzero fzero = refl
orth₃₅ₗ353 fzero (fsuc fzero) = refl
orth₃₅ₗ353 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ353 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ353 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ353 = line-bound≡ B₃₅ A₃₅ₗ353 9 refl

--   叶 354: 路径 (8, 6, 5, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ354 : Fin 1 → Fin 3 → Trit
A₃₅ₗ354 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ354 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ354 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₅ₗ354 fzero fzero = refl
orth₃₅ₗ354 fzero (fsuc fzero) = refl
orth₃₅ₗ354 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ354 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ354 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ354 = line-bound≡ B₃₅ A₃₅ₗ354 9 refl

--   叶 355: 路径 (8, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ355 : Fin 2 → Fin 1
s₃₅ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 356: 路径 (8, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ356 : Fin 2 → Fin 1
s₃₅ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 357: 路径 (8, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ357 : Fin 2 → Fin 1
s₃₅ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 358: 路径 (8, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ358 : Fin 3 → Fin 1
s₃₅ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 359: 路径 (8, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ359 : Fin 3 → Fin 1
s₃₅ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 360: 路径 (8, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ360 : Fin 3 → Fin 1
s₃₅ₗ360 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 361: 路径 (8, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ361 : Fin 3 → Fin 1
s₃₅ₗ361 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 362: 路径 (8, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ362 : Fin 3 → Fin 1
s₃₅ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 363: 路径 (8, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ363 : Fin 3 → Fin 1
s₃₅ₗ363 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 364: 路径 (8, 7, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ364 : Fin 3 → Fin 1
s₃₅ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 365: 路径 (8, 7, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ365 : Fin 3 → Fin 1
s₃₅ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 366: 路径 (8, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ366 : Fin 2 → Fin 1
s₃₅ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 367: 路径 (8, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ367 : Fin 3 → Fin 1
s₃₅ₗ367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 368: 路径 (8, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ368 : Fin 3 → Fin 1
s₃₅ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 369: 路径 (8, 7, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ369 : Fin 3 → Fin 1
s₃₅ₗ369 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 370: 路径 (8, 7, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ370 : Fin 3 → Fin 1
s₃₅ₗ370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 371: 路径 (8, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ371 : Fin 3 → Fin 1
s₃₅ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 372: 路径 (8, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ372 : Fin 3 → Fin 1
s₃₅ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 373: 路径 (8, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ373 : Fin 3 → Fin 1
s₃₅ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 374: 路径 (8, 7, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ374 : Fin 3 → Fin 1
s₃₅ₗ374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 375: 路径 (8, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ375 : Fin 2 → Fin 1
s₃₅ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 376: 路径 (8, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ376 : Fin 2 → Fin 1
s₃₅ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 377: 路径 (8, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ377 : Fin 3 → Fin 1
s₃₅ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 378: 路径 (8, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ378 : Fin 3 → Fin 1
s₃₅ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 379: 路径 (8, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ379 : Fin 3 → Fin 1
s₃₅ₗ379 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 380: 路径 (8, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ380 : Fin 3 → Fin 1
s₃₅ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 381: 路径 (8, 7, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ381 : Fin 1 → Fin 3 → Trit
A₃₅ₗ381 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ381 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ381 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ381 fzero fzero = refl
orth₃₅ₗ381 fzero (fsuc fzero) = refl
orth₃₅ₗ381 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ381 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ381 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ381 = line-bound≡ B₃₅ A₃₅ₗ381 9 refl

--   叶 382: 路径 (8, 7, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ382 : Fin 3 → Fin 1
s₃₅ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 383: 路径 (8, 7, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ383 : Fin 3 → Fin 1
s₃₅ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 384: 路径 (8, 7, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ384 : Fin 3 → Fin 1
s₃₅ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 385: 路径 (8, 7, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ385 : Fin 3 → Fin 1
s₃₅ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 386: 路径 (8, 7, 4, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ386 : Fin 1 → Fin 3 → Trit
A₃₅ₗ386 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ386 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ386 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ386 fzero fzero = refl
orth₃₅ₗ386 fzero (fsuc fzero) = refl
orth₃₅ₗ386 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ386 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ386 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ386 = line-bound≡ B₃₅ A₃₅ₗ386 9 refl

--   叶 387: 路径 (8, 7, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ387 : Fin 2 → Fin 1
s₃₅ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 388: 路径 (8, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ388 : Fin 2 → Fin 1
s₃₅ₗ388 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 389: 路径 (8, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ389 : Fin 3 → Fin 1
s₃₅ₗ389 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 390: 路径 (8, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ390 : Fin 3 → Fin 1
s₃₅ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 391: 路径 (8, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ391 : Fin 3 → Fin 1
s₃₅ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 392: 路径 (8, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ392 : Fin 3 → Fin 1
s₃₅ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 393: 路径 (8, 7, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ393 : Fin 3 → Fin 1
s₃₅ₗ393 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 394: 路径 (8, 7, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ394 : Fin 3 → Fin 1
s₃₅ₗ394 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 395: 路径 (8, 7, 5, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ395 : Fin 3 → Fin 1
s₃₅ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 396: 路径 (8, 7, 5, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ396 : Fin 3 → Fin 1
s₃₅ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 397: 路径 (8, 7, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ397 : Fin 2 → Fin 1
s₃₅ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 398: 路径 (8, 7, 5, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ398 : Fin 1 → Fin 3 → Trit
A₃₅ₗ398 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ398 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ398 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ398 fzero fzero = refl
orth₃₅ₗ398 fzero (fsuc fzero) = refl
orth₃₅ₗ398 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ398 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ398 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ398 = line-bound≡ B₃₅ A₃₅ₗ398 9 refl

--   叶 399: 路径 (8, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ399 : Fin 3 → Fin 1
s₃₅ₗ399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 400: 路径 (8, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ400 : Fin 3 → Fin 1
s₃₅ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 401: 路径 (8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ401 : Fin 3 → Fin 1
s₃₅ₗ401 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 402: 路径 (8, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ402 : Fin 3 → Fin 1
s₃₅ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 403: 路径 (8, 7, 5, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ403 : Fin 1 → Fin 3 → Trit
A₃₅ₗ403 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ403 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ403 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ403 fzero fzero = refl
orth₃₅ₗ403 fzero (fsuc fzero) = refl
orth₃₅ₗ403 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ403 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ403 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ403 = line-bound≡ B₃₅ A₃₅ₗ403 9 refl

--   叶 404: 路径 (8, 7, 5, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ404 : Fin 1 → Fin 3 → Trit
A₃₅ₗ404 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ404 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ404 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ404 fzero fzero = refl
orth₃₅ₗ404 fzero (fsuc fzero) = refl
orth₃₅ₗ404 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ404 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ404 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ404 = line-bound≡ B₃₅ A₃₅ₗ404 9 refl

--   叶 405: 路径 (8, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ405 : Fin 2 → Fin 1
s₃₅ₗ405 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 406: 路径 (8, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ406 : Fin 2 → Fin 1
s₃₅ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 407: 路径 (8, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ407 : Fin 3 → Fin 1
s₃₅ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 408: 路径 (8, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ408 : Fin 3 → Fin 1
s₃₅ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 409: 路径 (8, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ409 : Fin 3 → Fin 1
s₃₅ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 410: 路径 (8, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ410 : Fin 3 → Fin 1
s₃₅ₗ410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 411: 路径 (8, 7, 6, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ411 : Fin 1 → Fin 3 → Trit
A₃₅ₗ411 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ411 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ411 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ411 fzero fzero = refl
orth₃₅ₗ411 fzero (fsuc fzero) = refl
orth₃₅ₗ411 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ411 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ411 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ411 = line-bound≡ B₃₅ A₃₅ₗ411 9 refl

--   叶 412: 路径 (8, 7, 6, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ412 : Fin 1 → Fin 3 → Trit
A₃₅ₗ412 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ412 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ412 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ412 fzero fzero = refl
orth₃₅ₗ412 fzero (fsuc fzero) = refl
orth₃₅ₗ412 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ412 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ412 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ412 = line-bound≡ B₃₅ A₃₅ₗ412 9 refl

--   叶 413: 路径 (8, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ413 : Fin 3 → Fin 1
s₃₅ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 414: 路径 (8, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ414 : Fin 3 → Fin 1
s₃₅ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 415: 路径 (8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ415 : Fin 3 → Fin 1
s₃₅ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 416: 路径 (8, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ416 : Fin 3 → Fin 1
s₃₅ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 417: 路径 (8, 7, 6, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ417 : Fin 1 → Fin 3 → Trit
A₃₅ₗ417 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ417 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ417 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ417 fzero fzero = refl
orth₃₅ₗ417 fzero (fsuc fzero) = refl
orth₃₅ₗ417 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ417 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ417 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ417 = line-bound≡ B₃₅ A₃₅ₗ417 9 refl

--   叶 418: 路径 (8, 7, 6, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ418 : Fin 1 → Fin 3 → Trit
A₃₅ₗ418 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ418 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ418 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ418 fzero fzero = refl
orth₃₅ₗ418 fzero (fsuc fzero) = refl
orth₃₅ₗ418 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ418 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ418 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ418 = line-bound≡ B₃₅ A₃₅ₗ418 9 refl

--   叶 419: 路径 (8, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ419 : Fin 2 → Fin 1
s₃₅ₗ419 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 420: 路径 (8, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ420 : Fin 3 → Fin 1
s₃₅ₗ420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 421: 路径 (8, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ421 : Fin 3 → Fin 1
s₃₅ₗ421 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 422: 路径 (8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ422 : Fin 3 → Fin 1
s₃₅ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (8, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ423 : Fin 3 → Fin 1
s₃₅ₗ423 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 424: 路径 (8, 7, 6, 5, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ424 : Fin 1 → Fin 3 → Trit
A₃₅ₗ424 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ424 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ424 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ424 fzero fzero = refl
orth₃₅ₗ424 fzero (fsuc fzero) = refl
orth₃₅ₗ424 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ424 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ424 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ424 = line-bound≡ B₃₅ A₃₅ₗ424 9 refl

--   叶 425: 路径 (8, 7, 6, 5, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ425 : Fin 1 → Fin 3 → Trit
A₃₅ₗ425 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ425 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ425 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ425 fzero fzero = refl
orth₃₅ₗ425 fzero (fsuc fzero) = refl
orth₃₅ₗ425 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ425 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ425 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ425 = line-bound≡ B₃₅ A₃₅ₗ425 9 refl

--   叶 426: 路径 (8, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ426 : Fin 3 → Fin 1
s₃₅ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 427: 路径 (8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ427 : Fin 3 → Fin 1
s₃₅ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 428: 路径 (8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ428 : Fin 3 → Fin 1
s₃₅ₗ428 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 429: 路径 (8, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ429 : Fin 3 → Fin 1
s₃₅ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (8, 7, 6, 5, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ430 : Fin 1 → Fin 3 → Trit
A₃₅ₗ430 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ430 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ430 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ430 fzero fzero = refl
orth₃₅ₗ430 fzero (fsuc fzero) = refl
orth₃₅ₗ430 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ430 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ430 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ430 = line-bound≡ B₃₅ A₃₅ₗ430 9 refl

--   叶 431: 路径 (8, 7, 6, 5, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ431 : Fin 1 → Fin 3 → Trit
A₃₅ₗ431 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ431 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ431 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₅ₗ431 fzero fzero = refl
orth₃₅ₗ431 fzero (fsuc fzero) = refl
orth₃₅ₗ431 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ431 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ431 = line-bound≡ B₃₅ A₃₅ₗ431 9 refl

--   叶 432: 路径 (8, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ432 : Fin 2 → Fin 1
s₃₅ₗ432 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 433: 路径 (8, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ433 : Fin 2 → Fin 1
s₃₅ₗ433 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 434: 路径 (8, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ434 : Fin 2 → Fin 1
s₃₅ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 435: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ435 : Fin 2 → Fin 1
s₃₅ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 436: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ436 : Fin 2 → Fin 1
s₃₅ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₈ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
sub₃₅k₀t₈ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ433 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ432 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₅ₗ431 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ431 9 hyp₃₅ₗ431 ≤-refl
                 , leaf 1 3 A₃₅ₗ430 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ430 9 hyp₃₅ₗ430 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ428 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₅ₗ425 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ425 9 hyp₃₅ₗ425 ≤-refl
              , leaf 1 3 A₃₅ₗ424 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ424 9 hyp₃₅ₗ424 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ423 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ421 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ419 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ418 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ418 9 hyp₃₅ₗ418 ≤-refl
              , leaf 1 3 A₃₅ₗ417 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ417 9 hyp₃₅ₗ417 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ412 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ412 9 hyp₃₅ₗ412 ≤-refl
           , leaf 1 3 A₃₅ₗ411 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ411 9 hyp₃₅ₗ411 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ405 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ404 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ404 9 hyp₃₅ₗ404 ≤-refl
              , leaf 1 3 A₃₅ₗ403 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ403 9 hyp₃₅ₗ403 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ401 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ398 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ398 9 hyp₃₅ₗ398 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ394 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ393 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ389 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ388 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ386 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ386 9 hyp₃₅ₗ386 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ381 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ381 9 hyp₃₅ₗ381 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ379 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ369 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ363 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ361 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ360 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ354 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ354 9 hyp₃₅ₗ354 ≤-refl
              , leaf 1 3 A₃₅ₗ353 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ353 9 hyp₃₅ₗ353 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ348 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ348 9 hyp₃₅ₗ348 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ347 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ346 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ337 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ337 9 hyp₃₅ₗ337 ≤-refl
           , leaf 1 3 A₃₅ₗ336 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ336 9 hyp₃₅ₗ336 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₅ₗ331 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ331 9 hyp₃₅ₗ331 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ318 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ318 9 hyp₃₅ₗ318 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ313 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ313 9 hyp₃₅ₗ313 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ296 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ289 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ287 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ287 9 hyp₃₅ₗ287 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₅ₗ282 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ282 9 hyp₃₅ₗ282 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ276 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 9: 路径 (9), 325 片叶子
--   叶 437: 路径 (9, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ437 : Fin 3 → Fin 1
s₃₅ₗ437 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 438: 路径 (9, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ438 : Fin 3 → Fin 1
s₃₅ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 439: 路径 (9, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ439 : Fin 3 → Fin 1
s₃₅ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 440: 路径 (9, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ440 : Fin 3 → Fin 1
s₃₅ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 441: 路径 (9, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ441 : Fin 3 → Fin 1
s₃₅ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 442: 路径 (9, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ442 : Fin 3 → Fin 1
s₃₅ₗ442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 443: 路径 (9, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ443 : Fin 3 → Fin 1
s₃₅ₗ443 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 444: 路径 (9, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ444 : Fin 3 → Fin 1
s₃₅ₗ444 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 445: 路径 (9, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ445 : Fin 2 → Fin 1
s₃₅ₗ445 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 446: 路径 (9, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ446 : Fin 3 → Fin 1
s₃₅ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 447: 路径 (9, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ447 : Fin 3 → Fin 1
s₃₅ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 448: 路径 (9, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ448 : Fin 3 → Fin 1
s₃₅ₗ448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 449: 路径 (9, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ449 : Fin 3 → Fin 1
s₃₅ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (9, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ450 : Fin 3 → Fin 1
s₃₅ₗ450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 451: 路径 (9, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ451 : Fin 3 → Fin 1
s₃₅ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 452: 路径 (9, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ452 : Fin 3 → Fin 1
s₃₅ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 453: 路径 (9, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ453 : Fin 3 → Fin 1
s₃₅ₗ453 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 454: 路径 (9, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ454 : Fin 2 → Fin 1
s₃₅ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 455: 路径 (9, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ455 : Fin 2 → Fin 1
s₃₅ₗ455 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 456: 路径 (9, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ456 : Fin 3 → Fin 1
s₃₅ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 457: 路径 (9, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ457 : Fin 3 → Fin 1
s₃₅ₗ457 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 458: 路径 (9, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ458 : Fin 3 → Fin 1
s₃₅ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 459: 路径 (9, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ459 : Fin 3 → Fin 1
s₃₅ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 460: 路径 (9, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ460 : Fin 3 → Fin 1
s₃₅ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 461: 路径 (9, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ461 : Fin 3 → Fin 1
s₃₅ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 462: 路径 (9, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ462 : Fin 3 → Fin 1
s₃₅ₗ462 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 463: 路径 (9, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ463 : Fin 3 → Fin 1
s₃₅ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 464: 路径 (9, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ464 : Fin 2 → Fin 1
s₃₅ₗ464 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 465: 路径 (9, 4, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ465 : Fin 1 → Fin 3 → Trit
A₃₅ₗ465 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ465 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ465 c k) ⊗ (ω₃₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ465 fzero fzero = refl
orth₃₅ₗ465 fzero (fsuc fzero) = refl
orth₃₅ₗ465 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ465 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ465 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ465 = line-bound≡ B₃₅ A₃₅ₗ465 9 refl

--   叶 466: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ466 : Fin 2 → Fin 1
s₃₅ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 467: 路径 (9, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ467 : Fin 3 → Fin 1
s₃₅ₗ467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 468: 路径 (9, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ468 : Fin 3 → Fin 1
s₃₅ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 469: 路径 (9, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ469 : Fin 3 → Fin 1
s₃₅ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 470: 路径 (9, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ470 : Fin 3 → Fin 1
s₃₅ₗ470 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 471: 路径 (9, 5, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ471 : Fin 1 → Fin 3 → Trit
A₃₅ₗ471 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ471 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ471 c k) ⊗ (ω₃₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ471 fzero fzero = refl
orth₃₅ₗ471 fzero (fsuc fzero) = refl
orth₃₅ₗ471 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ471 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ471 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ471 = line-bound≡ B₃₅ A₃₅ₗ471 9 refl

--   叶 472: 路径 (9, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ472 : Fin 3 → Fin 1
s₃₅ₗ472 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 473: 路径 (9, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ473 : Fin 3 → Fin 1
s₃₅ₗ473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 474: 路径 (9, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ474 : Fin 3 → Fin 1
s₃₅ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (9, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ475 : Fin 3 → Fin 1
s₃₅ₗ475 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 476: 路径 (9, 5, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ476 : Fin 1 → Fin 3 → Trit
A₃₅ₗ476 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ476 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ476 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ476 fzero fzero = refl
orth₃₅ₗ476 fzero (fsuc fzero) = refl
orth₃₅ₗ476 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ476 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ476 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ476 = line-bound≡ B₃₅ A₃₅ₗ476 9 refl

--   叶 477: 路径 (9, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ477 : Fin 2 → Fin 1
s₃₅ₗ477 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 478: 路径 (9, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ478 : Fin 3 → Fin 1
s₃₅ₗ478 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 479: 路径 (9, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ479 : Fin 3 → Fin 1
s₃₅ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 480: 路径 (9, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ480 : Fin 3 → Fin 1
s₃₅ₗ480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 481: 路径 (9, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ481 : Fin 3 → Fin 1
s₃₅ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 482: 路径 (9, 5, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ482 : Fin 1 → Fin 3 → Trit
A₃₅ₗ482 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ482 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ482 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ482 fzero fzero = refl
orth₃₅ₗ482 fzero (fsuc fzero) = refl
orth₃₅ₗ482 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ482 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ482 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ482 = line-bound≡ B₃₅ A₃₅ₗ482 9 refl

--   叶 483: 路径 (9, 5, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ483 : Fin 1 → Fin 3 → Trit
A₃₅ₗ483 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ483 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ483 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ483 fzero fzero = refl
orth₃₅ₗ483 fzero (fsuc fzero) = refl
orth₃₅ₗ483 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ483 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ483 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ483 = line-bound≡ B₃₅ A₃₅ₗ483 9 refl

--   叶 484: 路径 (9, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ484 : Fin 2 → Fin 1
s₃₅ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 485: 路径 (9, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ485 : Fin 2 → Fin 1
s₃₅ₗ485 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 486: 路径 (9, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ486 : Fin 3 → Fin 1
s₃₅ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 487: 路径 (9, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ487 : Fin 3 → Fin 1
s₃₅ₗ487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 488: 路径 (9, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ488 : Fin 3 → Fin 1
s₃₅ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 489: 路径 (9, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ489 : Fin 3 → Fin 1
s₃₅ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 490: 路径 (9, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ490 : Fin 3 → Fin 1
s₃₅ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 491: 路径 (9, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ491 : Fin 3 → Fin 1
s₃₅ₗ491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 492: 路径 (9, 6, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ492 : Fin 3 → Fin 1
s₃₅ₗ492 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 493: 路径 (9, 6, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ493 : Fin 3 → Fin 1
s₃₅ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 494: 路径 (9, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ494 : Fin 2 → Fin 1
s₃₅ₗ494 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 495: 路径 (9, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ495 : Fin 3 → Fin 1
s₃₅ₗ495 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 496: 路径 (9, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ496 : Fin 3 → Fin 1
s₃₅ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 497: 路径 (9, 6, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ497 : Fin 3 → Fin 1
s₃₅ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 498: 路径 (9, 6, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ498 : Fin 3 → Fin 1
s₃₅ₗ498 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 499: 路径 (9, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ499 : Fin 3 → Fin 1
s₃₅ₗ499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 500: 路径 (9, 6, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ500 : Fin 3 → Fin 1
s₃₅ₗ500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 501: 路径 (9, 6, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ501 : Fin 3 → Fin 1
s₃₅ₗ501 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 502: 路径 (9, 6, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ502 : Fin 3 → Fin 1
s₃₅ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 503: 路径 (9, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ503 : Fin 2 → Fin 1
s₃₅ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 504: 路径 (9, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ504 : Fin 2 → Fin 1
s₃₅ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 505: 路径 (9, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ505 : Fin 3 → Fin 1
s₃₅ₗ505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 506: 路径 (9, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ506 : Fin 3 → Fin 1
s₃₅ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 507: 路径 (9, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ507 : Fin 3 → Fin 1
s₃₅ₗ507 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 508: 路径 (9, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ508 : Fin 3 → Fin 1
s₃₅ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 509: 路径 (9, 6, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ509 : Fin 3 → Fin 1
s₃₅ₗ509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 510: 路径 (9, 6, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ510 : Fin 3 → Fin 1
s₃₅ₗ510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 511: 路径 (9, 6, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ511 : Fin 3 → Fin 1
s₃₅ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 512: 路径 (9, 6, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ512 : Fin 3 → Fin 1
s₃₅ₗ512 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 513: 路径 (9, 6, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ513 : Fin 2 → Fin 1
s₃₅ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 514: 路径 (9, 6, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ514 : Fin 1 → Fin 3 → Trit
A₃₅ₗ514 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ514 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ514 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ514 fzero fzero = refl
orth₃₅ₗ514 fzero (fsuc fzero) = refl
orth₃₅ₗ514 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ514 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ514 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ514 = line-bound≡ B₃₅ A₃₅ₗ514 9 refl

--   叶 515: 路径 (9, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ515 : Fin 2 → Fin 1
s₃₅ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 516: 路径 (9, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ516 : Fin 3 → Fin 1
s₃₅ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 517: 路径 (9, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ517 : Fin 3 → Fin 1
s₃₅ₗ517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 518: 路径 (9, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ518 : Fin 3 → Fin 1
s₃₅ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 519: 路径 (9, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ519 : Fin 3 → Fin 1
s₃₅ₗ519 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 520: 路径 (9, 6, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ520 : Fin 1 → Fin 3 → Trit
A₃₅ₗ520 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ520 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ520 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ520 fzero fzero = refl
orth₃₅ₗ520 fzero (fsuc fzero) = refl
orth₃₅ₗ520 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ520 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ520 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ520 = line-bound≡ B₃₅ A₃₅ₗ520 9 refl

--   叶 521: 路径 (9, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ521 : Fin 3 → Fin 1
s₃₅ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 522: 路径 (9, 6, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ522 : Fin 3 → Fin 1
s₃₅ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 523: 路径 (9, 6, 5, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ523 : Fin 3 → Fin 1
s₃₅ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 524: 路径 (9, 6, 5, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ524 : Fin 3 → Fin 1
s₃₅ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 525: 路径 (9, 6, 5, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ525 : Fin 1 → Fin 3 → Trit
A₃₅ₗ525 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ525 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ525 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ525 fzero fzero = refl
orth₃₅ₗ525 fzero (fsuc fzero) = refl
orth₃₅ₗ525 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ525 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ525 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ525 = line-bound≡ B₃₅ A₃₅ₗ525 9 refl

--   叶 526: 路径 (9, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ526 : Fin 2 → Fin 1
s₃₅ₗ526 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 527: 路径 (9, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ527 : Fin 3 → Fin 1
s₃₅ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 528: 路径 (9, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ528 : Fin 3 → Fin 1
s₃₅ₗ528 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 529: 路径 (9, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ529 : Fin 3 → Fin 1
s₃₅ₗ529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 530: 路径 (9, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ530 : Fin 3 → Fin 1
s₃₅ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 531: 路径 (9, 6, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ531 : Fin 1 → Fin 3 → Trit
A₃₅ₗ531 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ531 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ531 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ531 fzero fzero = refl
orth₃₅ₗ531 fzero (fsuc fzero) = refl
orth₃₅ₗ531 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ531 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ531 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ531 = line-bound≡ B₃₅ A₃₅ₗ531 9 refl

--   叶 532: 路径 (9, 6, 5, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ532 : Fin 1 → Fin 3 → Trit
A₃₅ₗ532 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ532 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ532 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ532 fzero fzero = refl
orth₃₅ₗ532 fzero (fsuc fzero) = refl
orth₃₅ₗ532 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ532 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ532 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ532 = line-bound≡ B₃₅ A₃₅ₗ532 9 refl

--   叶 533: 路径 (9, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ533 : Fin 2 → Fin 1
s₃₅ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 534: 路径 (9, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ534 : Fin 2 → Fin 1
s₃₅ₗ534 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 535: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ535 : Fin 2 → Fin 1
s₃₅ₗ535 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 536: 路径 (9, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ536 : Fin 3 → Fin 1
s₃₅ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 537: 路径 (9, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ537 : Fin 3 → Fin 1
s₃₅ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 538: 路径 (9, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ538 : Fin 3 → Fin 1
s₃₅ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 539: 路径 (9, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ539 : Fin 3 → Fin 1
s₃₅ₗ539 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 540: 路径 (9, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ540 : Fin 3 → Fin 1
s₃₅ₗ540 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 541: 路径 (9, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ541 : Fin 3 → Fin 1
s₃₅ₗ541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 542: 路径 (9, 7, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ542 : Fin 3 → Fin 1
s₃₅ₗ542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 543: 路径 (9, 7, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ543 : Fin 3 → Fin 1
s₃₅ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 544: 路径 (9, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ544 : Fin 2 → Fin 1
s₃₅ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 545: 路径 (9, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ545 : Fin 3 → Fin 1
s₃₅ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 546: 路径 (9, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ546 : Fin 3 → Fin 1
s₃₅ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 547: 路径 (9, 7, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ547 : Fin 3 → Fin 1
s₃₅ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 548: 路径 (9, 7, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ548 : Fin 3 → Fin 1
s₃₅ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 549: 路径 (9, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ549 : Fin 3 → Fin 1
s₃₅ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 550: 路径 (9, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ550 : Fin 3 → Fin 1
s₃₅ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 551: 路径 (9, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ551 : Fin 3 → Fin 1
s₃₅ₗ551 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 552: 路径 (9, 7, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ552 : Fin 3 → Fin 1
s₃₅ₗ552 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 553: 路径 (9, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ553 : Fin 2 → Fin 1
s₃₅ₗ553 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 554: 路径 (9, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ554 : Fin 2 → Fin 1
s₃₅ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 555: 路径 (9, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ555 : Fin 3 → Fin 1
s₃₅ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 556: 路径 (9, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ556 : Fin 3 → Fin 1
s₃₅ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 557: 路径 (9, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ557 : Fin 3 → Fin 1
s₃₅ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 558: 路径 (9, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ558 : Fin 3 → Fin 1
s₃₅ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 559: 路径 (9, 7, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ559 : Fin 3 → Fin 1
s₃₅ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 560: 路径 (9, 7, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ560 : Fin 3 → Fin 1
s₃₅ₗ560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 561: 路径 (9, 7, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ561 : Fin 3 → Fin 1
s₃₅ₗ561 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 562: 路径 (9, 7, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ562 : Fin 3 → Fin 1
s₃₅ₗ562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 563: 路径 (9, 7, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ563 : Fin 2 → Fin 1
s₃₅ₗ563 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 564: 路径 (9, 7, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ564 : Fin 1 → Fin 3 → Trit
A₃₅ₗ564 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ564 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ564 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ564 fzero fzero = refl
orth₃₅ₗ564 fzero (fsuc fzero) = refl
orth₃₅ₗ564 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ564 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ564 = line-bound≡ B₃₅ A₃₅ₗ564 9 refl

--   叶 565: 路径 (9, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ565 : Fin 2 → Fin 1
s₃₅ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 566: 路径 (9, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ566 : Fin 3 → Fin 1
s₃₅ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 567: 路径 (9, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ567 : Fin 3 → Fin 1
s₃₅ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 568: 路径 (9, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ568 : Fin 3 → Fin 1
s₃₅ₗ568 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 569: 路径 (9, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ569 : Fin 3 → Fin 1
s₃₅ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 570: 路径 (9, 7, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ570 : Fin 1 → Fin 3 → Trit
A₃₅ₗ570 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ570 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ570 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ570 fzero fzero = refl
orth₃₅ₗ570 fzero (fsuc fzero) = refl
orth₃₅ₗ570 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ570 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ570 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ570 = line-bound≡ B₃₅ A₃₅ₗ570 9 refl

--   叶 571: 路径 (9, 7, 5, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ571 : Fin 1 → Fin 3 → Trit
A₃₅ₗ571 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ571 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ571 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ571 fzero fzero = refl
orth₃₅ₗ571 fzero (fsuc fzero) = refl
orth₃₅ₗ571 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ571 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ571 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ571 = line-bound≡ B₃₅ A₃₅ₗ571 9 refl

--   叶 572: 路径 (9, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ572 : Fin 3 → Fin 1
s₃₅ₗ572 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 573: 路径 (9, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ573 : Fin 3 → Fin 1
s₃₅ₗ573 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 574: 路径 (9, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ574 : Fin 3 → Fin 1
s₃₅ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 575: 路径 (9, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ575 : Fin 3 → Fin 1
s₃₅ₗ575 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 576: 路径 (9, 7, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ576 : Fin 1 → Fin 3 → Trit
A₃₅ₗ576 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ576 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ576 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ576 fzero fzero = refl
orth₃₅ₗ576 fzero (fsuc fzero) = refl
orth₃₅ₗ576 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ576 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ576 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ576 = line-bound≡ B₃₅ A₃₅ₗ576 9 refl

--   叶 577: 路径 (9, 7, 5, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ577 : Fin 1 → Fin 3 → Trit
A₃₅ₗ577 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ577 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ577 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ577 fzero fzero = refl
orth₃₅ₗ577 fzero (fsuc fzero) = refl
orth₃₅ₗ577 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ577 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ577 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ577 = line-bound≡ B₃₅ A₃₅ₗ577 9 refl

--   叶 578: 路径 (9, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ578 : Fin 2 → Fin 1
s₃₅ₗ578 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 579: 路径 (9, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ579 : Fin 2 → Fin 1
s₃₅ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 580: 路径 (9, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ580 : Fin 3 → Fin 1
s₃₅ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 581: 路径 (9, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ581 : Fin 3 → Fin 1
s₃₅ₗ581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 582: 路径 (9, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ582 : Fin 3 → Fin 1
s₃₅ₗ582 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 583: 路径 (9, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ583 : Fin 3 → Fin 1
s₃₅ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 584: 路径 (9, 7, 6, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ584 : Fin 1 → Fin 3 → Trit
A₃₅ₗ584 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ584 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ584 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ584 fzero fzero = refl
orth₃₅ₗ584 fzero (fsuc fzero) = refl
orth₃₅ₗ584 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ584 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ584 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ584 = line-bound≡ B₃₅ A₃₅ₗ584 9 refl

--   叶 585: 路径 (9, 7, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ585 : Fin 3 → Fin 1
s₃₅ₗ585 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 586: 路径 (9, 7, 6, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ586 : Fin 3 → Fin 1
s₃₅ₗ586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 587: 路径 (9, 7, 6, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ587 : Fin 3 → Fin 1
s₃₅ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 588: 路径 (9, 7, 6, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ588 : Fin 3 → Fin 1
s₃₅ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 589: 路径 (9, 7, 6, 3, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ589 : Fin 1 → Fin 3 → Trit
A₃₅ₗ589 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ589 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ589 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ589 fzero fzero = refl
orth₃₅ₗ589 fzero (fsuc fzero) = refl
orth₃₅ₗ589 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ589 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ589 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ589 = line-bound≡ B₃₅ A₃₅ₗ589 9 refl

--   叶 590: 路径 (9, 7, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ590 : Fin 2 → Fin 1
s₃₅ₗ590 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 591: 路径 (9, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ591 : Fin 3 → Fin 1
s₃₅ₗ591 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 592: 路径 (9, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ592 : Fin 3 → Fin 1
s₃₅ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 593: 路径 (9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ593 : Fin 3 → Fin 1
s₃₅ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 594: 路径 (9, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ594 : Fin 3 → Fin 1
s₃₅ₗ594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 595: 路径 (9, 7, 6, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ595 : Fin 1 → Fin 3 → Trit
A₃₅ₗ595 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ595 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ595 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ595 fzero fzero = refl
orth₃₅ₗ595 fzero (fsuc fzero) = refl
orth₃₅ₗ595 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ595 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ595 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ595 = line-bound≡ B₃₅ A₃₅ₗ595 9 refl

--   叶 596: 路径 (9, 7, 6, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ596 : Fin 1 → Fin 3 → Trit
A₃₅ₗ596 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ596 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ596 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ596 fzero fzero = refl
orth₃₅ₗ596 fzero (fsuc fzero) = refl
orth₃₅ₗ596 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ596 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ596 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ596 = line-bound≡ B₃₅ A₃₅ₗ596 9 refl

--   叶 597: 路径 (9, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ597 : Fin 2 → Fin 1
s₃₅ₗ597 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 598: 路径 (9, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ598 : Fin 3 → Fin 1
s₃₅ₗ598 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 599: 路径 (9, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ599 : Fin 3 → Fin 1
s₃₅ₗ599 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 600: 路径 (9, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ600 : Fin 3 → Fin 1
s₃₅ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 601: 路径 (9, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ601 : Fin 3 → Fin 1
s₃₅ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 602: 路径 (9, 7, 6, 5, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ602 : Fin 1 → Fin 3 → Trit
A₃₅ₗ602 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ602 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ602 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ602 fzero fzero = refl
orth₃₅ₗ602 fzero (fsuc fzero) = refl
orth₃₅ₗ602 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ602 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ602 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ602 = line-bound≡ B₃₅ A₃₅ₗ602 9 refl

--   叶 603: 路径 (9, 7, 6, 5, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ603 : Fin 1 → Fin 3 → Trit
A₃₅ₗ603 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ603 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ603 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ603 fzero fzero = refl
orth₃₅ₗ603 fzero (fsuc fzero) = refl
orth₃₅ₗ603 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ603 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ603 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ603 = line-bound≡ B₃₅ A₃₅ₗ603 9 refl

--   叶 604: 路径 (9, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ604 : Fin 3 → Fin 1
s₃₅ₗ604 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 605: 路径 (9, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ605 : Fin 3 → Fin 1
s₃₅ₗ605 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 606: 路径 (9, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ606 : Fin 3 → Fin 1
s₃₅ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (9, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ607 : Fin 3 → Fin 1
s₃₅ₗ607 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 608: 路径 (9, 7, 6, 5, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ608 : Fin 1 → Fin 3 → Trit
A₃₅ₗ608 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ608 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ608 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₅ₗ608 fzero fzero = refl
orth₃₅ₗ608 fzero (fsuc fzero) = refl
orth₃₅ₗ608 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ608 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ608 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ608 = line-bound≡ B₃₅ A₃₅ₗ608 9 refl

--   叶 609: 路径 (9, 7, 6, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ609 : Fin 1 → Fin 3 → Trit
A₃₅ₗ609 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ609 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ609 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ609 fzero fzero = refl
orth₃₅ₗ609 fzero (fsuc fzero) = refl
orth₃₅ₗ609 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ609 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ609 = line-bound≡ B₃₅ A₃₅ₗ609 9 refl

--   叶 610: 路径 (9, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ610 : Fin 2 → Fin 1
s₃₅ₗ610 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 611: 路径 (9, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ611 : Fin 2 → Fin 1
s₃₅ₗ611 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 612: 路径 (9, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ612 : Fin 2 → Fin 1
s₃₅ₗ612 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 613: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ613 : Fin 2 → Fin 1
s₃₅ₗ613 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 614: 路径 (9, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ614 : Fin 3 → Fin 1
s₃₅ₗ614 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 615: 路径 (9, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ615 : Fin 3 → Fin 1
s₃₅ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 616: 路径 (9, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ616 : Fin 3 → Fin 1
s₃₅ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 617: 路径 (9, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ617 : Fin 3 → Fin 1
s₃₅ₗ617 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 618: 路径 (9, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ618 : Fin 3 → Fin 1
s₃₅ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 619: 路径 (9, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ619 : Fin 3 → Fin 1
s₃₅ₗ619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 620: 路径 (9, 8, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ620 : Fin 3 → Fin 1
s₃₅ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 621: 路径 (9, 8, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ621 : Fin 3 → Fin 1
s₃₅ₗ621 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 622: 路径 (9, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ622 : Fin 2 → Fin 1
s₃₅ₗ622 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 623: 路径 (9, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ623 : Fin 3 → Fin 1
s₃₅ₗ623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 624: 路径 (9, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ624 : Fin 3 → Fin 1
s₃₅ₗ624 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 625: 路径 (9, 8, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ625 : Fin 3 → Fin 1
s₃₅ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 626: 路径 (9, 8, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ626 : Fin 3 → Fin 1
s₃₅ₗ626 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 627: 路径 (9, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ627 : Fin 3 → Fin 1
s₃₅ₗ627 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 628: 路径 (9, 8, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ628 : Fin 3 → Fin 1
s₃₅ₗ628 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 629: 路径 (9, 8, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ629 : Fin 3 → Fin 1
s₃₅ₗ629 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 630: 路径 (9, 8, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ630 : Fin 3 → Fin 1
s₃₅ₗ630 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 631: 路径 (9, 8, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ631 : Fin 2 → Fin 1
s₃₅ₗ631 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 632: 路径 (9, 8, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ632 : Fin 2 → Fin 1
s₃₅ₗ632 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 633: 路径 (9, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ633 : Fin 3 → Fin 1
s₃₅ₗ633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 634: 路径 (9, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ634 : Fin 3 → Fin 1
s₃₅ₗ634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 635: 路径 (9, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ635 : Fin 3 → Fin 1
s₃₅ₗ635 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 636: 路径 (9, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ636 : Fin 3 → Fin 1
s₃₅ₗ636 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 637: 路径 (9, 8, 4, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ637 : Fin 1 → Fin 3 → Trit
A₃₅ₗ637 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ637 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ637 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ637 fzero fzero = refl
orth₃₅ₗ637 fzero (fsuc fzero) = refl
orth₃₅ₗ637 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ637 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ637 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ637 = line-bound≡ B₃₅ A₃₅ₗ637 9 refl

--   叶 638: 路径 (9, 8, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ638 : Fin 1 → Fin 3 → Trit
A₃₅ₗ638 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ638 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ638 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ638 fzero fzero = refl
orth₃₅ₗ638 fzero (fsuc fzero) = refl
orth₃₅ₗ638 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ638 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ638 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ638 = line-bound≡ B₃₅ A₃₅ₗ638 9 refl

--   叶 639: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ639 : Fin 2 → Fin 1
s₃₅ₗ639 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 640: 路径 (9, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ640 : Fin 3 → Fin 1
s₃₅ₗ640 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 641: 路径 (9, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ641 : Fin 3 → Fin 1
s₃₅ₗ641 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 642: 路径 (9, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ642 : Fin 3 → Fin 1
s₃₅ₗ642 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 643: 路径 (9, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ643 : Fin 3 → Fin 1
s₃₅ₗ643 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 644: 路径 (9, 8, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ644 : Fin 1 → Fin 3 → Trit
A₃₅ₗ644 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ644 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ644 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ644 fzero fzero = refl
orth₃₅ₗ644 fzero (fsuc fzero) = refl
orth₃₅ₗ644 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ644 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ644 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ644 = line-bound≡ B₃₅ A₃₅ₗ644 9 refl

--   叶 645: 路径 (9, 8, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ645 : Fin 3 → Fin 1
s₃₅ₗ645 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 646: 路径 (9, 8, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ646 : Fin 3 → Fin 1
s₃₅ₗ646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 647: 路径 (9, 8, 5, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ647 : Fin 3 → Fin 1
s₃₅ₗ647 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 648: 路径 (9, 8, 5, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ648 : Fin 3 → Fin 1
s₃₅ₗ648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 649: 路径 (9, 8, 5, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ649 : Fin 1 → Fin 3 → Trit
A₃₅ₗ649 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ649 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ649 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ649 fzero fzero = refl
orth₃₅ₗ649 fzero (fsuc fzero) = refl
orth₃₅ₗ649 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ649 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ649 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ649 = line-bound≡ B₃₅ A₃₅ₗ649 9 refl

--   叶 650: 路径 (9, 8, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ650 : Fin 2 → Fin 1
s₃₅ₗ650 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 651: 路径 (9, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ651 : Fin 3 → Fin 1
s₃₅ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 652: 路径 (9, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ652 : Fin 3 → Fin 1
s₃₅ₗ652 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 653: 路径 (9, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ653 : Fin 3 → Fin 1
s₃₅ₗ653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 654: 路径 (9, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ654 : Fin 3 → Fin 1
s₃₅ₗ654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 655: 路径 (9, 8, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ655 : Fin 1 → Fin 3 → Trit
A₃₅ₗ655 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ655 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ655 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ655 fzero fzero = refl
orth₃₅ₗ655 fzero (fsuc fzero) = refl
orth₃₅ₗ655 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ655 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ655 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ655 = line-bound≡ B₃₅ A₃₅ₗ655 9 refl

--   叶 656: 路径 (9, 8, 5, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ656 : Fin 1 → Fin 3 → Trit
A₃₅ₗ656 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ656 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ656 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ656 fzero fzero = refl
orth₃₅ₗ656 fzero (fsuc fzero) = refl
orth₃₅ₗ656 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ656 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ656 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ656 = line-bound≡ B₃₅ A₃₅ₗ656 9 refl

--   叶 657: 路径 (9, 8, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ657 : Fin 2 → Fin 1
s₃₅ₗ657 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 658: 路径 (9, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ658 : Fin 2 → Fin 1
s₃₅ₗ658 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 659: 路径 (9, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ659 : Fin 3 → Fin 1
s₃₅ₗ659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 660: 路径 (9, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ660 : Fin 3 → Fin 1
s₃₅ₗ660 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 661: 路径 (9, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ661 : Fin 3 → Fin 1
s₃₅ₗ661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 662: 路径 (9, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ662 : Fin 3 → Fin 1
s₃₅ₗ662 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 663: 路径 (9, 8, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ663 : Fin 3 → Fin 1
s₃₅ₗ663 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 664: 路径 (9, 8, 6, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ664 : Fin 3 → Fin 1
s₃₅ₗ664 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 665: 路径 (9, 8, 6, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ665 : Fin 3 → Fin 1
s₃₅ₗ665 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 666: 路径 (9, 8, 6, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ666 : Fin 3 → Fin 1
s₃₅ₗ666 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 667: 路径 (9, 8, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ667 : Fin 2 → Fin 1
s₃₅ₗ667 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 668: 路径 (9, 8, 6, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ668 : Fin 1 → Fin 3 → Trit
A₃₅ₗ668 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ668 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ668 c k) ⊗ (ω₃₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ668 fzero fzero = refl
orth₃₅ₗ668 fzero (fsuc fzero) = refl
orth₃₅ₗ668 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ668 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ668 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ668 = line-bound≡ B₃₅ A₃₅ₗ668 9 refl

--   叶 669: 路径 (9, 8, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ669 : Fin 3 → Fin 1
s₃₅ₗ669 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 670: 路径 (9, 8, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ670 : Fin 3 → Fin 1
s₃₅ₗ670 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 671: 路径 (9, 8, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ671 : Fin 3 → Fin 1
s₃₅ₗ671 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 672: 路径 (9, 8, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ672 : Fin 3 → Fin 1
s₃₅ₗ672 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 673: 路径 (9, 8, 6, 4, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ673 : Fin 1 → Fin 3 → Trit
A₃₅ₗ673 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ673 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ673 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ673 fzero fzero = refl
orth₃₅ₗ673 fzero (fsuc fzero) = refl
orth₃₅ₗ673 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ673 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ673 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ673 = line-bound≡ B₃₅ A₃₅ₗ673 9 refl

--   叶 674: 路径 (9, 8, 6, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ674 : Fin 1 → Fin 3 → Trit
A₃₅ₗ674 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ674 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ674 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ674 fzero fzero = refl
orth₃₅ₗ674 fzero (fsuc fzero) = refl
orth₃₅ₗ674 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ674 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ674 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ674 = line-bound≡ B₃₅ A₃₅ₗ674 9 refl

--   叶 675: 路径 (9, 8, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ675 : Fin 2 → Fin 1
s₃₅ₗ675 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 676: 路径 (9, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ676 : Fin 3 → Fin 1
s₃₅ₗ676 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 677: 路径 (9, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ677 : Fin 3 → Fin 1
s₃₅ₗ677 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 678: 路径 (9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ678 : Fin 3 → Fin 1
s₃₅ₗ678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 679: 路径 (9, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ679 : Fin 3 → Fin 1
s₃₅ₗ679 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 680: 路径 (9, 8, 6, 5, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ680 : Fin 1 → Fin 3 → Trit
A₃₅ₗ680 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ680 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ680 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ680 fzero fzero = refl
orth₃₅ₗ680 fzero (fsuc fzero) = refl
orth₃₅ₗ680 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ680 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ680 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ680 = line-bound≡ B₃₅ A₃₅ₗ680 9 refl

--   叶 681: 路径 (9, 8, 6, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ681 : Fin 1 → Fin 3 → Trit
A₃₅ₗ681 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ681 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ681 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ681 fzero fzero = refl
orth₃₅ₗ681 fzero (fsuc fzero) = refl
orth₃₅ₗ681 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ681 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ681 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ681 = line-bound≡ B₃₅ A₃₅ₗ681 9 refl

--   叶 682: 路径 (9, 8, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ682 : Fin 3 → Fin 1
s₃₅ₗ682 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 683: 路径 (9, 8, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ683 : Fin 3 → Fin 1
s₃₅ₗ683 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 684: 路径 (9, 8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ684 : Fin 3 → Fin 1
s₃₅ₗ684 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 685: 路径 (9, 8, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ685 : Fin 3 → Fin 1
s₃₅ₗ685 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 686: 路径 (9, 8, 6, 5, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ686 : Fin 1 → Fin 3 → Trit
A₃₅ₗ686 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ686 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ686 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ686 fzero fzero = refl
orth₃₅ₗ686 fzero (fsuc fzero) = refl
orth₃₅ₗ686 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ686 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ686 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ686 = line-bound≡ B₃₅ A₃₅ₗ686 9 refl

--   叶 687: 路径 (9, 8, 6, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ687 : Fin 1 → Fin 3 → Trit
A₃₅ₗ687 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ687 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ687 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ687 fzero fzero = refl
orth₃₅ₗ687 fzero (fsuc fzero) = refl
orth₃₅ₗ687 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ687 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ687 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ687 = line-bound≡ B₃₅ A₃₅ₗ687 9 refl

--   叶 688: 路径 (9, 8, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ688 : Fin 2 → Fin 1
s₃₅ₗ688 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 689: 路径 (9, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ689 : Fin 2 → Fin 1
s₃₅ₗ689 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 690: 路径 (9, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ690 : Fin 2 → Fin 1
s₃₅ₗ690 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 691: 路径 (9, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ691 : Fin 3 → Fin 1
s₃₅ₗ691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 692: 路径 (9, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ692 : Fin 3 → Fin 1
s₃₅ₗ692 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 693: 路径 (9, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ693 : Fin 3 → Fin 1
s₃₅ₗ693 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 694: 路径 (9, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ694 : Fin 3 → Fin 1
s₃₅ₗ694 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 695: 路径 (9, 8, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ695 : Fin 3 → Fin 1
s₃₅ₗ695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 696: 路径 (9, 8, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ696 : Fin 3 → Fin 1
s₃₅ₗ696 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 697: 路径 (9, 8, 7, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ697 : Fin 3 → Fin 1
s₃₅ₗ697 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 698: 路径 (9, 8, 7, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ698 : Fin 3 → Fin 1
s₃₅ₗ698 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 699: 路径 (9, 8, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ699 : Fin 2 → Fin 1
s₃₅ₗ699 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 700: 路径 (9, 8, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ700 : Fin 3 → Fin 1
s₃₅ₗ700 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 701: 路径 (9, 8, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ701 : Fin 3 → Fin 1
s₃₅ₗ701 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 702: 路径 (9, 8, 7, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ702 : Fin 3 → Fin 1
s₃₅ₗ702 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 703: 路径 (9, 8, 7, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ703 : Fin 3 → Fin 1
s₃₅ₗ703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 704: 路径 (9, 8, 7, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ704 : Fin 3 → Fin 1
s₃₅ₗ704 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 705: 路径 (9, 8, 7, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ705 : Fin 3 → Fin 1
s₃₅ₗ705 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 706: 路径 (9, 8, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ706 : Fin 3 → Fin 1
s₃₅ₗ706 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 707: 路径 (9, 8, 7, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ707 : Fin 3 → Fin 1
s₃₅ₗ707 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 708: 路径 (9, 8, 7, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ708 : Fin 2 → Fin 1
s₃₅ₗ708 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 709: 路径 (9, 8, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ709 : Fin 2 → Fin 1
s₃₅ₗ709 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 710: 路径 (9, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ710 : Fin 3 → Fin 1
s₃₅ₗ710 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 711: 路径 (9, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ711 : Fin 3 → Fin 1
s₃₅ₗ711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 712: 路径 (9, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ712 : Fin 3 → Fin 1
s₃₅ₗ712 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 713: 路径 (9, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ713 : Fin 3 → Fin 1
s₃₅ₗ713 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 714: 路径 (9, 8, 7, 4, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ714 : Fin 1 → Fin 3 → Trit
A₃₅ₗ714 fzero = vec₃ T₂ T₁ T₀
orth₃₅ₗ714 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ714 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ714 fzero fzero = refl
orth₃₅ₗ714 fzero (fsuc fzero) = refl
orth₃₅ₗ714 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ714 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ714 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ714 = line-bound≡ B₃₅ A₃₅ₗ714 9 refl

--   叶 715: 路径 (9, 8, 7, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ715 : Fin 1 → Fin 3 → Trit
A₃₅ₗ715 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ715 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ715 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ715 fzero fzero = refl
orth₃₅ₗ715 fzero (fsuc fzero) = refl
orth₃₅ₗ715 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ715 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ715 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ715 = line-bound≡ B₃₅ A₃₅ₗ715 9 refl

--   叶 716: 路径 (9, 8, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ716 : Fin 2 → Fin 1
s₃₅ₗ716 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 717: 路径 (9, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ717 : Fin 3 → Fin 1
s₃₅ₗ717 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 718: 路径 (9, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ718 : Fin 3 → Fin 1
s₃₅ₗ718 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 719: 路径 (9, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ719 : Fin 3 → Fin 1
s₃₅ₗ719 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 720: 路径 (9, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ720 : Fin 3 → Fin 1
s₃₅ₗ720 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 721: 路径 (9, 8, 7, 5, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ721 : Fin 1 → Fin 3 → Trit
A₃₅ₗ721 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ721 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ721 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ721 fzero fzero = refl
orth₃₅ₗ721 fzero (fsuc fzero) = refl
orth₃₅ₗ721 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ721 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ721 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ721 = line-bound≡ B₃₅ A₃₅ₗ721 9 refl

--   叶 722: 路径 (9, 8, 7, 5, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ722 : Fin 1 → Fin 3 → Trit
A₃₅ₗ722 fzero = vec₃ T₁ T₁ T₁
orth₃₅ₗ722 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ722 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ722 fzero fzero = refl
orth₃₅ₗ722 fzero (fsuc fzero) = refl
orth₃₅ₗ722 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ722 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ722 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ722 = line-bound≡ B₃₅ A₃₅ₗ722 9 refl

--   叶 723: 路径 (9, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ723 : Fin 3 → Fin 1
s₃₅ₗ723 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 724: 路径 (9, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ724 : Fin 3 → Fin 1
s₃₅ₗ724 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 725: 路径 (9, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ725 : Fin 3 → Fin 1
s₃₅ₗ725 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 726: 路径 (9, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ726 : Fin 3 → Fin 1
s₃₅ₗ726 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 727: 路径 (9, 8, 7, 5, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ727 : Fin 1 → Fin 3 → Trit
A₃₅ₗ727 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ727 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ727 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ727 fzero fzero = refl
orth₃₅ₗ727 fzero (fsuc fzero) = refl
orth₃₅ₗ727 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ727 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ727 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ727 = line-bound≡ B₃₅ A₃₅ₗ727 9 refl

--   叶 728: 路径 (9, 8, 7, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ728 : Fin 1 → Fin 3 → Trit
A₃₅ₗ728 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ728 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ728 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ728 fzero fzero = refl
orth₃₅ₗ728 fzero (fsuc fzero) = refl
orth₃₅ₗ728 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ728 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ728 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ728 = line-bound≡ B₃₅ A₃₅ₗ728 9 refl

--   叶 729: 路径 (9, 8, 7, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ729 : Fin 2 → Fin 1
s₃₅ₗ729 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 730: 路径 (9, 8, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ730 : Fin 2 → Fin 1
s₃₅ₗ730 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 731: 路径 (9, 8, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ731 : Fin 3 → Fin 1
s₃₅ₗ731 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 732: 路径 (9, 8, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ732 : Fin 3 → Fin 1
s₃₅ₗ732 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 733: 路径 (9, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ733 : Fin 3 → Fin 1
s₃₅ₗ733 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 734: 路径 (9, 8, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ734 : Fin 3 → Fin 1
s₃₅ₗ734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 735: 路径 (9, 8, 7, 6, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ735 : Fin 1 → Fin 3 → Trit
A₃₅ₗ735 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ735 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ735 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ735 fzero fzero = refl
orth₃₅ₗ735 fzero (fsuc fzero) = refl
orth₃₅ₗ735 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ735 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ735 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ735 = line-bound≡ B₃₅ A₃₅ₗ735 9 refl

--   叶 736: 路径 (9, 8, 7, 6, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ736 : Fin 1 → Fin 3 → Trit
A₃₅ₗ736 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ736 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ736 c k) ⊗ (ω₃₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ736 fzero fzero = refl
orth₃₅ₗ736 fzero (fsuc fzero) = refl
orth₃₅ₗ736 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ736 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ736 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ736 = line-bound≡ B₃₅ A₃₅ₗ736 9 refl

--   叶 737: 路径 (9, 8, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ737 : Fin 3 → Fin 1
s₃₅ₗ737 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 738: 路径 (9, 8, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ738 : Fin 3 → Fin 1
s₃₅ₗ738 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 739: 路径 (9, 8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ739 : Fin 3 → Fin 1
s₃₅ₗ739 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 740: 路径 (9, 8, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ740 : Fin 3 → Fin 1
s₃₅ₗ740 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 741: 路径 (9, 8, 7, 6, 4, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ741 : Fin 1 → Fin 3 → Trit
A₃₅ₗ741 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ741 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ741 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ741 fzero fzero = refl
orth₃₅ₗ741 fzero (fsuc fzero) = refl
orth₃₅ₗ741 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ741 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ741 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ741 = line-bound≡ B₃₅ A₃₅ₗ741 9 refl

--   叶 742: 路径 (9, 8, 7, 6, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ742 : Fin 1 → Fin 3 → Trit
A₃₅ₗ742 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ742 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ742 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ742 fzero fzero = refl
orth₃₅ₗ742 fzero (fsuc fzero) = refl
orth₃₅ₗ742 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ742 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ742 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ742 = line-bound≡ B₃₅ A₃₅ₗ742 9 refl

--   叶 743: 路径 (9, 8, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ743 : Fin 2 → Fin 1
s₃₅ₗ743 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 744: 路径 (9, 8, 7, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ744 : Fin 3 → Fin 1
s₃₅ₗ744 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 745: 路径 (9, 8, 7, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ745 : Fin 3 → Fin 1
s₃₅ₗ745 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 746: 路径 (9, 8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ746 : Fin 3 → Fin 1
s₃₅ₗ746 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 747: 路径 (9, 8, 7, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ747 : Fin 3 → Fin 1
s₃₅ₗ747 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 748: 路径 (9, 8, 7, 6, 5, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ748 : Fin 1 → Fin 3 → Trit
A₃₅ₗ748 fzero = vec₃ T₁ T₂ T₁
orth₃₅ₗ748 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ748 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ748 fzero fzero = refl
orth₃₅ₗ748 fzero (fsuc fzero) = refl
orth₃₅ₗ748 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ748 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ748 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ748 = line-bound≡ B₃₅ A₃₅ₗ748 9 refl

--   叶 749: 路径 (9, 8, 7, 6, 5, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ749 : Fin 1 → Fin 3 → Trit
A₃₅ₗ749 fzero = vec₃ T₂ T₂ T₁
orth₃₅ₗ749 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ749 c k) ⊗ (ω₃₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₅ₗ749 fzero fzero = refl
orth₃₅ₗ749 fzero (fsuc fzero) = refl
orth₃₅ₗ749 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ749 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ749 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ749 = line-bound≡ B₃₅ A₃₅ₗ749 9 refl

--   叶 750: 路径 (9, 8, 7, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ750 : Fin 3 → Fin 1
s₃₅ₗ750 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 751: 路径 (9, 8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ751 : Fin 3 → Fin 1
s₃₅ₗ751 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 752: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ752 : Fin 3 → Fin 1
s₃₅ₗ752 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 753: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₅ₗ753 : Fin 3 → Fin 1
s₃₅ₗ753 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 754: 路径 (9, 8, 7, 6, 5, 4, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ754 : Fin 1 → Fin 3 → Trit
A₃₅ₗ754 fzero = vec₃ T₂ T₁ T₁
orth₃₅ₗ754 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ754 c k) ⊗ (ω₃₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₅ₗ754 fzero fzero = refl
orth₃₅ₗ754 fzero (fsuc fzero) = refl
orth₃₅ₗ754 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ754 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ754 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ754 = line-bound≡ B₃₅ A₃₅ₗ754 9 refl

--   叶 755: 路径 (9, 8, 7, 6, 5, 4, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₅ₗ755 : Fin 1 → Fin 3 → Trit
A₃₅ₗ755 fzero = vec₃ T₁ T₁ T₀
orth₃₅ₗ755 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₅ₗ755 c k) ⊗ (ω₃₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₅ₗ755 fzero fzero = refl
orth₃₅ₗ755 fzero (fsuc fzero) = refl
orth₃₅ₗ755 fzero (fsuc (fsuc fzero)) = refl
hyp₃₅ₗ755 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅ₗ755 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅ₗ755 = line-bound≡ B₃₅ A₃₅ₗ755 9 refl

--   叶 756: 路径 (9, 8, 7, 6, 5, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ756 : Fin 2 → Fin 1
s₃₅ₗ756 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 757: 路径 (9, 8, 7, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ757 : Fin 2 → Fin 1
s₃₅ₗ757 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 758: 路径 (9, 8, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ758 : Fin 2 → Fin 1
s₃₅ₗ758 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 759: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ759 : Fin 2 → Fin 1
s₃₅ₗ759 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 760: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ760 : Fin 2 → Fin 1
s₃₅ₗ760 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 761: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₅ₗ761 : Fin 2 → Fin 1
s₃₅ₗ761 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₅k₀t₉ : BT 13 12 3 ω₃₅ (Pos 3) (Out 3) T₃₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
sub₃₅k₀t₉ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ761 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ760 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ759 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ758 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ757 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ756 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₃₅ₗ755 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ755 9 hyp₃₅ₗ755 ≤-refl
                    , leaf 1 3 A₃₅ₗ754 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ754 9 hyp₃₅ₗ754 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ753 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ752 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ751 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ750 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₅ₗ749 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ749 9 hyp₃₅ₗ749 ≤-refl
                 , leaf 1 3 A₃₅ₗ748 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ748 9 hyp₃₅ₗ748 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ747 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ746 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ745 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ744 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ743 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₅ₗ742 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ742 9 hyp₃₅ₗ742 ≤-refl
                 , leaf 1 3 A₃₅ₗ741 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ741 9 hyp₃₅ₗ741 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ740 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ739 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ738 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ737 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₅ₗ736 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ736 9 hyp₃₅ₗ736 ≤-refl
              , leaf 1 3 A₃₅ₗ735 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ735 9 hyp₃₅ₗ735 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ733 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ732 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ731 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ730 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ729 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₅ₗ728 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ728 9 hyp₃₅ₗ728 ≤-refl
                 , leaf 1 3 A₃₅ₗ727 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ727 9 hyp₃₅ₗ727 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ726 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ725 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ724 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ723 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₅ₗ722 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ722 9 hyp₃₅ₗ722 ≤-refl
              , leaf 1 3 A₃₅ₗ721 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ721 9 hyp₃₅ₗ721 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ720 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ719 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ718 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ717 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ716 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ715 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ715 9 hyp₃₅ₗ715 ≤-refl
              , leaf 1 3 A₃₅ₗ714 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ714 9 hyp₃₅ₗ714 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ713 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ712 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ710 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ709 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ708 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ707 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ706 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ705 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ704 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ702 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ701 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ700 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ699 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ698 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ697 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ696 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ694 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ693 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ692 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ690 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ689 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ688 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₅ₗ687 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ687 9 hyp₃₅ₗ687 ≤-refl
                 , leaf 1 3 A₃₅ₗ686 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ686 9 hyp₃₅ₗ686 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ685 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ684 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ683 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ682 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₅ₗ681 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ681 9 hyp₃₅ₗ681 ≤-refl
              , leaf 1 3 A₃₅ₗ680 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ680 9 hyp₃₅ₗ680 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ679 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ677 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ676 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ675 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ674 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ674 9 hyp₃₅ₗ674 ≤-refl
              , leaf 1 3 A₃₅ₗ673 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ673 9 hyp₃₅ₗ673 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ672 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ671 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ670 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ669 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ668 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ668 9 hyp₃₅ₗ668 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ667 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ666 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ665 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ664 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ663 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ662 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ660 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ658 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ657 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ656 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ656 9 hyp₃₅ₗ656 ≤-refl
              , leaf 1 3 A₃₅ₗ655 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ655 9 hyp₃₅ₗ655 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ652 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ650 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ649 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ649 9 hyp₃₅ₗ649 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ647 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ645 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ644 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ644 9 hyp₃₅ₗ644 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ643 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ642 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ641 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ640 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ639 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ638 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ638 9 hyp₃₅ₗ638 ≤-refl
           , leaf 1 3 A₃₅ₗ637 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ637 9 hyp₃₅ₗ637 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ636 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ635 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ632 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ631 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ630 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ629 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ628 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ627 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ626 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ624 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ622 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ621 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ617 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ614 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ613 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ612 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ611 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ610 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₅ₗ609 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ609 9 hyp₃₅ₗ609 ≤-refl
                 , leaf 1 3 A₃₅ₗ608 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ608 9 hyp₃₅ₗ608 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ607 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ605 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ604 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₅ₗ603 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ603 9 hyp₃₅ₗ603 ≤-refl
              , leaf 1 3 A₃₅ₗ602 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ602 9 hyp₃₅ₗ602 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ599 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ598 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ597 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ596 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ596 9 hyp₃₅ₗ596 ≤-refl
              , leaf 1 3 A₃₅ₗ595 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ595 9 hyp₃₅ₗ595 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ591 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ590 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ589 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ589 9 hyp₃₅ₗ589 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ585 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ584 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ584 9 hyp₃₅ₗ584 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ582 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ578 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ577 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ577 9 hyp₃₅ₗ577 ≤-refl
              , leaf 1 3 A₃₅ₗ576 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ576 9 hyp₃₅ₗ576 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ575 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ573 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ572 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ571 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ571 9 hyp₃₅ₗ571 ≤-refl
           , leaf 1 3 A₃₅ₗ570 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ570 9 hyp₃₅ₗ570 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ568 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ564 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ564 9 hyp₃₅ₗ564 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ563 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ561 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ553 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ552 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ551 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ540 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ539 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ535 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ534 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ532 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ532 9 hyp₃₅ₗ532 ≤-refl
              , leaf 1 3 A₃₅ₗ531 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ531 9 hyp₃₅ₗ531 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ528 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ526 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₅ₗ525 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ525 9 hyp₃₅ₗ525 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₅ₗ520 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ520 9 hyp₃₅ₗ520 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ519 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ514 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ514 9 hyp₃₅ₗ514 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ512 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ507 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ501 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ498 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ495 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ494 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ492 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ485 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ483 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ483 9 hyp₃₅ₗ483 ≤-refl
           , leaf 1 3 A₃₅ₗ482 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ482 9 hyp₃₅ₗ482 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ478 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ477 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₅ₗ476 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ476 9 hyp₃₅ₗ476 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ475 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ472 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₅ₗ471 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ471 9 hyp₃₅ₗ471 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ470 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , leaf 1 3 A₃₅ₗ465 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₅ₗ465 9 hyp₃₅ₗ465 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ464 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ462 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ457 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ455 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ453 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₅ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₅ₗ445 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ444 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ443 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₅ₗ437 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

