{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36Part0GF3
-- M55 重条目分册 36 的树的第 0 部分（762 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy36DataGF3; 主模块 TensorRankLeaves3Heavy36GF3 把各部分接回去并给出 V₃₆-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy36Part0GF3 where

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
-- 树的第 0 部分: 762 片叶子, 10 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (0), 1 片叶子
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ0 : Fin 3 → Fin 1
s₃₆ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₆k₀t₀ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ fzero) (suc zero)
sub₃₆k₀t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
       )
    )

-- 子树 1: 路径 (1), 3 片叶子
--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ1 : Fin 3 → Fin 1
s₃₆ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ2 : Fin 3 → Fin 1
s₃₆ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (1, 1, 1), 选格 [0, 1, 2], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ3 : Fin 3 → Fin 1
s₃₆ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₆k₀t₁ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc fzero)) (suc (suc zero))
sub₃₆k₀t₁ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 2: 路径 (2), 5 片叶子
--   叶 4: 路径 (2, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ4 : Fin 3 → Fin 1
s₃₆ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 5: 路径 (2, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ5 : Fin 3 → Fin 1
s₃₆ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 6: 路径 (2, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ6 : Fin 3 → Fin 1
s₃₆ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 7: 路径 (2, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ7 : Fin 3 → Fin 1
s₃₆ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (2, 2), 选格 [0, 1], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ8 : Fin 2 → Fin 1
s₃₆ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₂ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc fzero))) (suc (suc (suc zero)))
sub₃₆k₀t₂ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 3: 路径 (3), 10 片叶子
--   叶 9: 路径 (3, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ9 : Fin 3 → Fin 1
s₃₆ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 10: 路径 (3, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ10 : Fin 3 → Fin 1
s₃₆ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 11: 路径 (3, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ11 : Fin 3 → Fin 1
s₃₆ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 12: 路径 (3, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ12 : Fin 3 → Fin 1
s₃₆ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 13: 路径 (3, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ13 : Fin 3 → Fin 1
s₃₆ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 14: 路径 (3, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ14 : Fin 3 → Fin 1
s₃₆ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (3, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ15 : Fin 3 → Fin 1
s₃₆ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 16: 路径 (3, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ16 : Fin 3 → Fin 1
s₃₆ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 17: 路径 (3, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ17 : Fin 2 → Fin 1
s₃₆ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 18: 路径 (3, 3), 选格 [0, 1], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ18 : Fin 2 → Fin 1
s₃₆ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₃ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc fzero)))) (suc (suc (suc (suc zero))))
sub₃₆k₀t₃ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 4: 路径 (4), 20 片叶子
--   叶 19: 路径 (4, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ19 : Fin 3 → Fin 1
s₃₆ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (4, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ20 : Fin 3 → Fin 1
s₃₆ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 21: 路径 (4, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ21 : Fin 3 → Fin 1
s₃₆ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 22: 路径 (4, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ22 : Fin 3 → Fin 1
s₃₆ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 23: 路径 (4, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ23 : Fin 3 → Fin 1
s₃₆ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 24: 路径 (4, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ24 : Fin 3 → Fin 1
s₃₆ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 25: 路径 (4, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ25 : Fin 3 → Fin 1
s₃₆ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 26: 路径 (4, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ26 : Fin 3 → Fin 1
s₃₆ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 27: 路径 (4, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ27 : Fin 2 → Fin 1
s₃₆ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 28: 路径 (4, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ28 : Fin 3 → Fin 1
s₃₆ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 29: 路径 (4, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ29 : Fin 3 → Fin 1
s₃₆ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 30: 路径 (4, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ30 : Fin 3 → Fin 1
s₃₆ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (4, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ31 : Fin 3 → Fin 1
s₃₆ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 32: 路径 (4, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ32 : Fin 3 → Fin 1
s₃₆ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (4, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ33 : Fin 3 → Fin 1
s₃₆ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 34: 路径 (4, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ34 : Fin 3 → Fin 1
s₃₆ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 35: 路径 (4, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ35 : Fin 3 → Fin 1
s₃₆ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 36: 路径 (4, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ36 : Fin 2 → Fin 1
s₃₆ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 37: 路径 (4, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ37 : Fin 2 → Fin 1
s₃₆ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 38: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ38 : Fin 2 → Fin 1
s₃₆ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₄ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (suc (suc (suc (suc (suc zero)))))
sub₃₆k₀t₄ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 5: 路径 (5), 40 片叶子
--   叶 39: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ39 : Fin 3 → Fin 1
s₃₆ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (5, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ40 : Fin 3 → Fin 1
s₃₆ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 41: 路径 (5, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ41 : Fin 3 → Fin 1
s₃₆ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 42: 路径 (5, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ42 : Fin 3 → Fin 1
s₃₆ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (5, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ43 : Fin 3 → Fin 1
s₃₆ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 44: 路径 (5, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ44 : Fin 3 → Fin 1
s₃₆ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 45: 路径 (5, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ45 : Fin 3 → Fin 1
s₃₆ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 46: 路径 (5, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ46 : Fin 3 → Fin 1
s₃₆ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 47: 路径 (5, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ47 : Fin 2 → Fin 1
s₃₆ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 48: 路径 (5, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ48 : Fin 3 → Fin 1
s₃₆ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 49: 路径 (5, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ49 : Fin 3 → Fin 1
s₃₆ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 50: 路径 (5, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ50 : Fin 3 → Fin 1
s₃₆ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 51: 路径 (5, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ51 : Fin 3 → Fin 1
s₃₆ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 52: 路径 (5, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ52 : Fin 3 → Fin 1
s₃₆ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 53: 路径 (5, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ53 : Fin 3 → Fin 1
s₃₆ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 54: 路径 (5, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ54 : Fin 3 → Fin 1
s₃₆ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 55: 路径 (5, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ55 : Fin 3 → Fin 1
s₃₆ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 56: 路径 (5, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ56 : Fin 2 → Fin 1
s₃₆ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 57: 路径 (5, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ57 : Fin 2 → Fin 1
s₃₆ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 58: 路径 (5, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ58 : Fin 3 → Fin 1
s₃₆ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 59: 路径 (5, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ59 : Fin 3 → Fin 1
s₃₆ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 60: 路径 (5, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ60 : Fin 3 → Fin 1
s₃₆ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 61: 路径 (5, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ61 : Fin 3 → Fin 1
s₃₆ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 62: 路径 (5, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ62 : Fin 3 → Fin 1
s₃₆ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 63: 路径 (5, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ63 : Fin 3 → Fin 1
s₃₆ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 64: 路径 (5, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ64 : Fin 3 → Fin 1
s₃₆ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 65: 路径 (5, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ65 : Fin 3 → Fin 1
s₃₆ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 66: 路径 (5, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ66 : Fin 2 → Fin 1
s₃₆ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 67: 路径 (5, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ67 : Fin 3 → Fin 1
s₃₆ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 68: 路径 (5, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ68 : Fin 3 → Fin 1
s₃₆ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 69: 路径 (5, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ69 : Fin 3 → Fin 1
s₃₆ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 70: 路径 (5, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ70 : Fin 3 → Fin 1
s₃₆ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (5, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ71 : Fin 3 → Fin 1
s₃₆ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 72: 路径 (5, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ72 : Fin 3 → Fin 1
s₃₆ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 73: 路径 (5, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ73 : Fin 3 → Fin 1
s₃₆ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 74: 路径 (5, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ74 : Fin 3 → Fin 1
s₃₆ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 75: 路径 (5, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ75 : Fin 2 → Fin 1
s₃₆ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 76: 路径 (5, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ76 : Fin 2 → Fin 1
s₃₆ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 77: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ77 : Fin 2 → Fin 1
s₃₆ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 78: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ78 : Fin 2 → Fin 1
s₃₆ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₅ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (suc (suc (suc (suc (suc (suc zero))))))
sub₃₆k₀t₅ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 6: 路径 (6), 80 片叶子
--   叶 79: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ79 : Fin 3 → Fin 1
s₃₆ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (6, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ80 : Fin 3 → Fin 1
s₃₆ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 81: 路径 (6, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ81 : Fin 3 → Fin 1
s₃₆ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 82: 路径 (6, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ82 : Fin 3 → Fin 1
s₃₆ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 83: 路径 (6, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ83 : Fin 3 → Fin 1
s₃₆ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 84: 路径 (6, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ84 : Fin 3 → Fin 1
s₃₆ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 85: 路径 (6, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ85 : Fin 3 → Fin 1
s₃₆ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 86: 路径 (6, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ86 : Fin 3 → Fin 1
s₃₆ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 87: 路径 (6, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ87 : Fin 2 → Fin 1
s₃₆ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 88: 路径 (6, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ88 : Fin 3 → Fin 1
s₃₆ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (6, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ89 : Fin 3 → Fin 1
s₃₆ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (6, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ90 : Fin 3 → Fin 1
s₃₆ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 91: 路径 (6, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ91 : Fin 3 → Fin 1
s₃₆ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 92: 路径 (6, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ92 : Fin 3 → Fin 1
s₃₆ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 93: 路径 (6, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ93 : Fin 3 → Fin 1
s₃₆ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 94: 路径 (6, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ94 : Fin 3 → Fin 1
s₃₆ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 95: 路径 (6, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ95 : Fin 3 → Fin 1
s₃₆ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (6, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ96 : Fin 2 → Fin 1
s₃₆ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 97: 路径 (6, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ97 : Fin 2 → Fin 1
s₃₆ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 98: 路径 (6, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ98 : Fin 3 → Fin 1
s₃₆ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 99: 路径 (6, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ99 : Fin 3 → Fin 1
s₃₆ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 100: 路径 (6, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ100 : Fin 3 → Fin 1
s₃₆ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 101: 路径 (6, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ101 : Fin 3 → Fin 1
s₃₆ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 102: 路径 (6, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ102 : Fin 3 → Fin 1
s₃₆ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (6, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ103 : Fin 3 → Fin 1
s₃₆ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 104: 路径 (6, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ104 : Fin 3 → Fin 1
s₃₆ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (6, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ105 : Fin 3 → Fin 1
s₃₆ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (6, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ106 : Fin 2 → Fin 1
s₃₆ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 107: 路径 (6, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ107 : Fin 3 → Fin 1
s₃₆ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 108: 路径 (6, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ108 : Fin 3 → Fin 1
s₃₆ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 109: 路径 (6, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ109 : Fin 3 → Fin 1
s₃₆ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 110: 路径 (6, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ110 : Fin 3 → Fin 1
s₃₆ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 111: 路径 (6, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ111 : Fin 3 → Fin 1
s₃₆ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 112: 路径 (6, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ112 : Fin 3 → Fin 1
s₃₆ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 113: 路径 (6, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ113 : Fin 3 → Fin 1
s₃₆ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 114: 路径 (6, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ114 : Fin 3 → Fin 1
s₃₆ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (6, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ115 : Fin 2 → Fin 1
s₃₆ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 116: 路径 (6, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ116 : Fin 2 → Fin 1
s₃₆ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 117: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ117 : Fin 2 → Fin 1
s₃₆ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 118: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ118 : Fin 3 → Fin 1
s₃₆ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 119: 路径 (6, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ119 : Fin 3 → Fin 1
s₃₆ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (6, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ120 : Fin 3 → Fin 1
s₃₆ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 121: 路径 (6, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ121 : Fin 3 → Fin 1
s₃₆ₗ121 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 122: 路径 (6, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ122 : Fin 3 → Fin 1
s₃₆ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 123: 路径 (6, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ123 : Fin 3 → Fin 1
s₃₆ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 124: 路径 (6, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ124 : Fin 3 → Fin 1
s₃₆ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 125: 路径 (6, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ125 : Fin 3 → Fin 1
s₃₆ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 126: 路径 (6, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ126 : Fin 2 → Fin 1
s₃₆ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 127: 路径 (6, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ127 : Fin 3 → Fin 1
s₃₆ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 128: 路径 (6, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ128 : Fin 3 → Fin 1
s₃₆ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 129: 路径 (6, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ129 : Fin 3 → Fin 1
s₃₆ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 130: 路径 (6, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ130 : Fin 3 → Fin 1
s₃₆ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 131: 路径 (6, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ131 : Fin 3 → Fin 1
s₃₆ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 132: 路径 (6, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ132 : Fin 3 → Fin 1
s₃₆ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 133: 路径 (6, 5, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ133 : Fin 3 → Fin 1
s₃₆ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 134: 路径 (6, 5, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ134 : Fin 3 → Fin 1
s₃₆ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 135: 路径 (6, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ135 : Fin 2 → Fin 1
s₃₆ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 136: 路径 (6, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ136 : Fin 2 → Fin 1
s₃₆ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (6, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ137 : Fin 3 → Fin 1
s₃₆ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 138: 路径 (6, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ138 : Fin 3 → Fin 1
s₃₆ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 139: 路径 (6, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ139 : Fin 3 → Fin 1
s₃₆ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 140: 路径 (6, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ140 : Fin 3 → Fin 1
s₃₆ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 141: 路径 (6, 5, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ141 : Fin 3 → Fin 1
s₃₆ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 142: 路径 (6, 5, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ142 : Fin 3 → Fin 1
s₃₆ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 143: 路径 (6, 5, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ143 : Fin 3 → Fin 1
s₃₆ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 144: 路径 (6, 5, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ144 : Fin 3 → Fin 1
s₃₆ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (6, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ145 : Fin 2 → Fin 1
s₃₆ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 146: 路径 (6, 5, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ146 : Fin 3 → Fin 1
s₃₆ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 147: 路径 (6, 5, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ147 : Fin 3 → Fin 1
s₃₆ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (6, 5, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ148 : Fin 3 → Fin 1
s₃₆ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 149: 路径 (6, 5, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ149 : Fin 3 → Fin 1
s₃₆ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 150: 路径 (6, 5, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ150 : Fin 3 → Fin 1
s₃₆ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 151: 路径 (6, 5, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ151 : Fin 3 → Fin 1
s₃₆ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 152: 路径 (6, 5, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ152 : Fin 3 → Fin 1
s₃₆ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 153: 路径 (6, 5, 4, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ153 : Fin 3 → Fin 1
s₃₆ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 154: 路径 (6, 5, 4, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ154 : Fin 2 → Fin 1
s₃₆ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 155: 路径 (6, 5, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ155 : Fin 2 → Fin 1
s₃₆ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 156: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ156 : Fin 2 → Fin 1
s₃₆ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 157: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ157 : Fin 2 → Fin 1
s₃₆ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 158: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ158 : Fin 2 → Fin 1
s₃₆ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₆ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (suc (suc (suc (suc (suc (suc (suc zero)))))))
sub₃₆k₀t₆ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ121 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 7: 路径 (7), 100 片叶子
--   叶 159: 路径 (7, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ159 : Fin 3 → Fin 1
s₃₆ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 160: 路径 (7, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ160 : Fin 3 → Fin 1
s₃₆ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 161: 路径 (7, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ161 : Fin 3 → Fin 1
s₃₆ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 162: 路径 (7, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ162 : Fin 3 → Fin 1
s₃₆ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 163: 路径 (7, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ163 : Fin 3 → Fin 1
s₃₆ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 164: 路径 (7, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ164 : Fin 3 → Fin 1
s₃₆ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 165: 路径 (7, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ165 : Fin 3 → Fin 1
s₃₆ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 166: 路径 (7, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ166 : Fin 3 → Fin 1
s₃₆ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 167: 路径 (7, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ167 : Fin 2 → Fin 1
s₃₆ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 168: 路径 (7, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ168 : Fin 3 → Fin 1
s₃₆ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 169: 路径 (7, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ169 : Fin 3 → Fin 1
s₃₆ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 170: 路径 (7, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ170 : Fin 3 → Fin 1
s₃₆ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 171: 路径 (7, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ171 : Fin 3 → Fin 1
s₃₆ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 172: 路径 (7, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ172 : Fin 3 → Fin 1
s₃₆ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 173: 路径 (7, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ173 : Fin 3 → Fin 1
s₃₆ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 174: 路径 (7, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ174 : Fin 3 → Fin 1
s₃₆ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 175: 路径 (7, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ175 : Fin 3 → Fin 1
s₃₆ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 176: 路径 (7, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ176 : Fin 2 → Fin 1
s₃₆ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 177: 路径 (7, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ177 : Fin 2 → Fin 1
s₃₆ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 178: 路径 (7, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ178 : Fin 3 → Fin 1
s₃₆ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 179: 路径 (7, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ179 : Fin 3 → Fin 1
s₃₆ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 180: 路径 (7, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ180 : Fin 3 → Fin 1
s₃₆ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 181: 路径 (7, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ181 : Fin 3 → Fin 1
s₃₆ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 182: 路径 (7, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ182 : Fin 3 → Fin 1
s₃₆ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (7, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ183 : Fin 3 → Fin 1
s₃₆ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 184: 路径 (7, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ184 : Fin 3 → Fin 1
s₃₆ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 185: 路径 (7, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ185 : Fin 3 → Fin 1
s₃₆ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 186: 路径 (7, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ186 : Fin 2 → Fin 1
s₃₆ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 187: 路径 (7, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ187 : Fin 3 → Fin 1
s₃₆ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (7, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ188 : Fin 3 → Fin 1
s₃₆ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 189: 路径 (7, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ189 : Fin 3 → Fin 1
s₃₆ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 190: 路径 (7, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ190 : Fin 3 → Fin 1
s₃₆ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 191: 路径 (7, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ191 : Fin 3 → Fin 1
s₃₆ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 192: 路径 (7, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ192 : Fin 3 → Fin 1
s₃₆ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 193: 路径 (7, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ193 : Fin 3 → Fin 1
s₃₆ₗ193 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 194: 路径 (7, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ194 : Fin 3 → Fin 1
s₃₆ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (7, 4, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ195 : Fin 2 → Fin 1
s₃₆ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 196: 路径 (7, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ196 : Fin 2 → Fin 1
s₃₆ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 197: 路径 (7, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ197 : Fin 2 → Fin 1
s₃₆ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 198: 路径 (7, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ198 : Fin 3 → Fin 1
s₃₆ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 199: 路径 (7, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ199 : Fin 3 → Fin 1
s₃₆ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 200: 路径 (7, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ200 : Fin 3 → Fin 1
s₃₆ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 201: 路径 (7, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ201 : Fin 3 → Fin 1
s₃₆ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (7, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ202 : Fin 3 → Fin 1
s₃₆ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 203: 路径 (7, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ203 : Fin 3 → Fin 1
s₃₆ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 204: 路径 (7, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ204 : Fin 3 → Fin 1
s₃₆ₗ204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 205: 路径 (7, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ205 : Fin 3 → Fin 1
s₃₆ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 206: 路径 (7, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ206 : Fin 2 → Fin 1
s₃₆ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 207: 路径 (7, 5, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ207 : Fin 1 → Fin 3 → Trit
A₃₆ₗ207 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ207 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ207 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ207 fzero fzero = refl
orth₃₆ₗ207 fzero (fsuc fzero) = refl
orth₃₆ₗ207 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ207 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ207 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ207 = line-bound≡ B₃₆ A₃₆ₗ207 9 refl

--   叶 208: 路径 (7, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ208 : Fin 3 → Fin 1
s₃₆ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 209: 路径 (7, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ209 : Fin 3 → Fin 1
s₃₆ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 210: 路径 (7, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ210 : Fin 3 → Fin 1
s₃₆ₗ210 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 211: 路径 (7, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ211 : Fin 3 → Fin 1
s₃₆ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 212: 路径 (7, 5, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ212 : Fin 3 → Fin 1
s₃₆ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 213: 路径 (7, 5, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ213 : Fin 3 → Fin 1
s₃₆ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 214: 路径 (7, 5, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ214 : Fin 3 → Fin 1
s₃₆ₗ214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 215: 路径 (7, 5, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ215 : Fin 3 → Fin 1
s₃₆ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 216: 路径 (7, 5, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ216 : Fin 2 → Fin 1
s₃₆ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 217: 路径 (7, 5, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ217 : Fin 1 → Fin 3 → Trit
A₃₆ₗ217 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ217 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ217 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ217 fzero fzero = refl
orth₃₆ₗ217 fzero (fsuc fzero) = refl
orth₃₆ₗ217 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ217 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ217 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ217 = line-bound≡ B₃₆ A₃₆ₗ217 9 refl

--   叶 218: 路径 (7, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ218 : Fin 2 → Fin 1
s₃₆ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (7, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ219 : Fin 2 → Fin 1
s₃₆ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (7, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ220 : Fin 3 → Fin 1
s₃₆ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 221: 路径 (7, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ221 : Fin 3 → Fin 1
s₃₆ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 222: 路径 (7, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ222 : Fin 3 → Fin 1
s₃₆ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 223: 路径 (7, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ223 : Fin 3 → Fin 1
s₃₆ₗ223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 224: 路径 (7, 6, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ224 : Fin 1 → Fin 3 → Trit
A₃₆ₗ224 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ224 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ224 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ224 fzero fzero = refl
orth₃₆ₗ224 fzero (fsuc fzero) = refl
orth₃₆ₗ224 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ224 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ224 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ224 = line-bound≡ B₃₆ A₃₆ₗ224 9 refl

--   叶 225: 路径 (7, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ225 : Fin 3 → Fin 1
s₃₆ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 226: 路径 (7, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ226 : Fin 3 → Fin 1
s₃₆ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 227: 路径 (7, 6, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ227 : Fin 3 → Fin 1
s₃₆ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 228: 路径 (7, 6, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ228 : Fin 3 → Fin 1
s₃₆ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 229: 路径 (7, 6, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ229 : Fin 1 → Fin 3 → Trit
A₃₆ₗ229 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ229 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ229 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ229 fzero fzero = refl
orth₃₆ₗ229 fzero (fsuc fzero) = refl
orth₃₆ₗ229 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ229 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ229 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ229 = line-bound≡ B₃₆ A₃₆ₗ229 9 refl

--   叶 230: 路径 (7, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ230 : Fin 2 → Fin 1
s₃₆ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 231: 路径 (7, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ231 : Fin 3 → Fin 1
s₃₆ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 232: 路径 (7, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ232 : Fin 3 → Fin 1
s₃₆ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 233: 路径 (7, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ233 : Fin 3 → Fin 1
s₃₆ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 234: 路径 (7, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ234 : Fin 3 → Fin 1
s₃₆ₗ234 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 235: 路径 (7, 6, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ235 : Fin 1 → Fin 3 → Trit
A₃₆ₗ235 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ235 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ235 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ235 fzero fzero = refl
orth₃₆ₗ235 fzero (fsuc fzero) = refl
orth₃₆ₗ235 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ235 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ235 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ235 = line-bound≡ B₃₆ A₃₆ₗ235 9 refl

--   叶 236: 路径 (7, 6, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ236 : Fin 3 → Fin 1
s₃₆ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 237: 路径 (7, 6, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ237 : Fin 3 → Fin 1
s₃₆ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 238: 路径 (7, 6, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ238 : Fin 3 → Fin 1
s₃₆ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 239: 路径 (7, 6, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ239 : Fin 3 → Fin 1
s₃₆ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 240: 路径 (7, 6, 4, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ240 : Fin 1 → Fin 3 → Trit
A₃₆ₗ240 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ240 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ240 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ240 fzero fzero = refl
orth₃₆ₗ240 fzero (fsuc fzero) = refl
orth₃₆ₗ240 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ240 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ240 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ240 = line-bound≡ B₃₆ A₃₆ₗ240 9 refl

--   叶 241: 路径 (7, 6, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ241 : Fin 2 → Fin 1
s₃₆ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 242: 路径 (7, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ242 : Fin 2 → Fin 1
s₃₆ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 243: 路径 (7, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ243 : Fin 3 → Fin 1
s₃₆ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 244: 路径 (7, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ244 : Fin 3 → Fin 1
s₃₆ₗ244 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 245: 路径 (7, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ245 : Fin 3 → Fin 1
s₃₆ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 246: 路径 (7, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ246 : Fin 3 → Fin 1
s₃₆ₗ246 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 247: 路径 (7, 6, 5, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ247 : Fin 1 → Fin 3 → Trit
A₃₆ₗ247 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ247 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ247 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ247 fzero fzero = refl
orth₃₆ₗ247 fzero (fsuc fzero) = refl
orth₃₆ₗ247 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ247 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ247 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ247 = line-bound≡ B₃₆ A₃₆ₗ247 9 refl

--   叶 248: 路径 (7, 6, 5, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ248 : Fin 1 → Fin 3 → Trit
A₃₆ₗ248 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ248 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ248 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ248 fzero fzero = refl
orth₃₆ₗ248 fzero (fsuc fzero) = refl
orth₃₆ₗ248 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ248 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ248 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ248 = line-bound≡ B₃₆ A₃₆ₗ248 9 refl

--   叶 249: 路径 (7, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ249 : Fin 3 → Fin 1
s₃₆ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 250: 路径 (7, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ250 : Fin 3 → Fin 1
s₃₆ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 251: 路径 (7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ251 : Fin 3 → Fin 1
s₃₆ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 252: 路径 (7, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ252 : Fin 3 → Fin 1
s₃₆ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 253: 路径 (7, 6, 5, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ253 : Fin 1 → Fin 3 → Trit
A₃₆ₗ253 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ253 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ253 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ253 fzero fzero = refl
orth₃₆ₗ253 fzero (fsuc fzero) = refl
orth₃₆ₗ253 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ253 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ253 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ253 = line-bound≡ B₃₆ A₃₆ₗ253 9 refl

--   叶 254: 路径 (7, 6, 5, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ254 : Fin 1 → Fin 3 → Trit
A₃₆ₗ254 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ254 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ254 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ254 fzero fzero = refl
orth₃₆ₗ254 fzero (fsuc fzero) = refl
orth₃₆ₗ254 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ254 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ254 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ254 = line-bound≡ B₃₆ A₃₆ₗ254 9 refl

--   叶 255: 路径 (7, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ255 : Fin 2 → Fin 1
s₃₆ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 256: 路径 (7, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ256 : Fin 2 → Fin 1
s₃₆ₗ256 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 257: 路径 (7, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ257 : Fin 2 → Fin 1
s₃₆ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 258: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ258 : Fin 2 → Fin 1
s₃₆ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₇ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
sub₃₆k₀t₇ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ256 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ254 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ254 9 hyp₃₆ₗ254 ≤-refl
              , leaf 1 3 A₃₆ₗ253 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ253 9 hyp₃₆ₗ253 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ248 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ248 9 hyp₃₆ₗ248 ≤-refl
           , leaf 1 3 A₃₆ₗ247 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ247 9 hyp₃₆ₗ247 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ246 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ244 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ240 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ240 9 hyp₃₆ₗ240 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ235 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ235 9 hyp₃₆ₗ235 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ234 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ229 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ229 9 hyp₃₆ₗ229 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ224 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ224 9 hyp₃₆ₗ224 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ217 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ217 9 hyp₃₆ₗ217 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ210 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ207 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ207 9 hyp₃₆ₗ207 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ193 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 8: 路径 (8), 178 片叶子
--   叶 259: 路径 (8, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ259 : Fin 3 → Fin 1
s₃₆ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 260: 路径 (8, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ260 : Fin 3 → Fin 1
s₃₆ₗ260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 261: 路径 (8, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ261 : Fin 3 → Fin 1
s₃₆ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 262: 路径 (8, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ262 : Fin 3 → Fin 1
s₃₆ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 263: 路径 (8, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ263 : Fin 3 → Fin 1
s₃₆ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 264: 路径 (8, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ264 : Fin 3 → Fin 1
s₃₆ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 265: 路径 (8, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ265 : Fin 3 → Fin 1
s₃₆ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 266: 路径 (8, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ266 : Fin 3 → Fin 1
s₃₆ₗ266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 267: 路径 (8, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ267 : Fin 2 → Fin 1
s₃₆ₗ267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 268: 路径 (8, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ268 : Fin 3 → Fin 1
s₃₆ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 269: 路径 (8, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ269 : Fin 3 → Fin 1
s₃₆ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 270: 路径 (8, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ270 : Fin 3 → Fin 1
s₃₆ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 271: 路径 (8, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ271 : Fin 3 → Fin 1
s₃₆ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 272: 路径 (8, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ272 : Fin 3 → Fin 1
s₃₆ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 273: 路径 (8, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ273 : Fin 3 → Fin 1
s₃₆ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 274: 路径 (8, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ274 : Fin 3 → Fin 1
s₃₆ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 275: 路径 (8, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ275 : Fin 3 → Fin 1
s₃₆ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 276: 路径 (8, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ276 : Fin 2 → Fin 1
s₃₆ₗ276 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 277: 路径 (8, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ277 : Fin 2 → Fin 1
s₃₆ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 278: 路径 (8, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ278 : Fin 3 → Fin 1
s₃₆ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 279: 路径 (8, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ279 : Fin 3 → Fin 1
s₃₆ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 280: 路径 (8, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ280 : Fin 3 → Fin 1
s₃₆ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 281: 路径 (8, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ281 : Fin 3 → Fin 1
s₃₆ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 282: 路径 (8, 4, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ282 : Fin 1 → Fin 3 → Trit
A₃₆ₗ282 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ282 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ282 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ282 fzero fzero = refl
orth₃₆ₗ282 fzero (fsuc fzero) = refl
orth₃₆ₗ282 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ282 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ282 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ282 = line-bound≡ B₃₆ A₃₆ₗ282 9 refl

--   叶 283: 路径 (8, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ283 : Fin 3 → Fin 1
s₃₆ₗ283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 284: 路径 (8, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ284 : Fin 3 → Fin 1
s₃₆ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 285: 路径 (8, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ285 : Fin 3 → Fin 1
s₃₆ₗ285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 286: 路径 (8, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ286 : Fin 3 → Fin 1
s₃₆ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 287: 路径 (8, 4, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ287 : Fin 1 → Fin 3 → Trit
A₃₆ₗ287 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ287 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ287 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ287 fzero fzero = refl
orth₃₆ₗ287 fzero (fsuc fzero) = refl
orth₃₆ₗ287 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ287 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ287 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ287 = line-bound≡ B₃₆ A₃₆ₗ287 9 refl

--   叶 288: 路径 (8, 4, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ288 : Fin 2 → Fin 1
s₃₆ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 289: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ289 : Fin 2 → Fin 1
s₃₆ₗ289 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 290: 路径 (8, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ290 : Fin 3 → Fin 1
s₃₆ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 291: 路径 (8, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ291 : Fin 3 → Fin 1
s₃₆ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 292: 路径 (8, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ292 : Fin 3 → Fin 1
s₃₆ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 293: 路径 (8, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ293 : Fin 3 → Fin 1
s₃₆ₗ293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 294: 路径 (8, 5, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ294 : Fin 3 → Fin 1
s₃₆ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 295: 路径 (8, 5, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ295 : Fin 3 → Fin 1
s₃₆ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 296: 路径 (8, 5, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ296 : Fin 3 → Fin 1
s₃₆ₗ296 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 297: 路径 (8, 5, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ297 : Fin 3 → Fin 1
s₃₆ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 298: 路径 (8, 5, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ298 : Fin 2 → Fin 1
s₃₆ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (8, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ299 : Fin 3 → Fin 1
s₃₆ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 300: 路径 (8, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ300 : Fin 3 → Fin 1
s₃₆ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 301: 路径 (8, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ301 : Fin 3 → Fin 1
s₃₆ₗ301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 302: 路径 (8, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ302 : Fin 3 → Fin 1
s₃₆ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 303: 路径 (8, 5, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ303 : Fin 3 → Fin 1
s₃₆ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 304: 路径 (8, 5, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ304 : Fin 3 → Fin 1
s₃₆ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 305: 路径 (8, 5, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ305 : Fin 3 → Fin 1
s₃₆ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 306: 路径 (8, 5, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ306 : Fin 3 → Fin 1
s₃₆ₗ306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 307: 路径 (8, 5, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ307 : Fin 2 → Fin 1
s₃₆ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 308: 路径 (8, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ308 : Fin 2 → Fin 1
s₃₆ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 309: 路径 (8, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ309 : Fin 3 → Fin 1
s₃₆ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 310: 路径 (8, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ310 : Fin 3 → Fin 1
s₃₆ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 311: 路径 (8, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ311 : Fin 3 → Fin 1
s₃₆ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 312: 路径 (8, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ312 : Fin 3 → Fin 1
s₃₆ₗ312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 313: 路径 (8, 5, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ313 : Fin 1 → Fin 3 → Trit
A₃₆ₗ313 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ313 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ313 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ313 fzero fzero = refl
orth₃₆ₗ313 fzero (fsuc fzero) = refl
orth₃₆ₗ313 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ313 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ313 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ313 = line-bound≡ B₃₆ A₃₆ₗ313 9 refl

--   叶 314: 路径 (8, 5, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ314 : Fin 3 → Fin 1
s₃₆ₗ314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 315: 路径 (8, 5, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ315 : Fin 3 → Fin 1
s₃₆ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 316: 路径 (8, 5, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ316 : Fin 3 → Fin 1
s₃₆ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 317: 路径 (8, 5, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ317 : Fin 3 → Fin 1
s₃₆ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 318: 路径 (8, 5, 4, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ318 : Fin 1 → Fin 3 → Trit
A₃₆ₗ318 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ318 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ318 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ318 fzero fzero = refl
orth₃₆ₗ318 fzero (fsuc fzero) = refl
orth₃₆ₗ318 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ318 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ318 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ318 = line-bound≡ B₃₆ A₃₆ₗ318 9 refl

--   叶 319: 路径 (8, 5, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ319 : Fin 2 → Fin 1
s₃₆ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 320: 路径 (8, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ320 : Fin 2 → Fin 1
s₃₆ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 321: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ321 : Fin 2 → Fin 1
s₃₆ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 322: 路径 (8, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ322 : Fin 3 → Fin 1
s₃₆ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 323: 路径 (8, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ323 : Fin 3 → Fin 1
s₃₆ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 324: 路径 (8, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ324 : Fin 3 → Fin 1
s₃₆ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 325: 路径 (8, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ325 : Fin 3 → Fin 1
s₃₆ₗ325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 326: 路径 (8, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ326 : Fin 3 → Fin 1
s₃₆ₗ326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 327: 路径 (8, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ327 : Fin 3 → Fin 1
s₃₆ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 328: 路径 (8, 6, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ328 : Fin 3 → Fin 1
s₃₆ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 329: 路径 (8, 6, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ329 : Fin 3 → Fin 1
s₃₆ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 330: 路径 (8, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ330 : Fin 2 → Fin 1
s₃₆ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 331: 路径 (8, 6, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ331 : Fin 1 → Fin 3 → Trit
A₃₆ₗ331 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ331 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ331 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ331 fzero fzero = refl
orth₃₆ₗ331 fzero (fsuc fzero) = refl
orth₃₆ₗ331 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ331 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ331 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ331 = line-bound≡ B₃₆ A₃₆ₗ331 9 refl

--   叶 332: 路径 (8, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ332 : Fin 3 → Fin 1
s₃₆ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 333: 路径 (8, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ333 : Fin 3 → Fin 1
s₃₆ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 334: 路径 (8, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ334 : Fin 3 → Fin 1
s₃₆ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 335: 路径 (8, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ335 : Fin 3 → Fin 1
s₃₆ₗ335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 336: 路径 (8, 6, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ336 : Fin 1 → Fin 3 → Trit
A₃₆ₗ336 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ336 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ336 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ336 fzero fzero = refl
orth₃₆ₗ336 fzero (fsuc fzero) = refl
orth₃₆ₗ336 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ336 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ336 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ336 = line-bound≡ B₃₆ A₃₆ₗ336 9 refl

--   叶 337: 路径 (8, 6, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ337 : Fin 1 → Fin 3 → Trit
A₃₆ₗ337 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ337 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ337 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ337 fzero fzero = refl
orth₃₆ₗ337 fzero (fsuc fzero) = refl
orth₃₆ₗ337 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ337 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ337 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ337 = line-bound≡ B₃₆ A₃₆ₗ337 9 refl

--   叶 338: 路径 (8, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ338 : Fin 2 → Fin 1
s₃₆ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 339: 路径 (8, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ339 : Fin 3 → Fin 1
s₃₆ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 340: 路径 (8, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ340 : Fin 3 → Fin 1
s₃₆ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 341: 路径 (8, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ341 : Fin 3 → Fin 1
s₃₆ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 342: 路径 (8, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ342 : Fin 3 → Fin 1
s₃₆ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 343: 路径 (8, 6, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ343 : Fin 3 → Fin 1
s₃₆ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 344: 路径 (8, 6, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ344 : Fin 3 → Fin 1
s₃₆ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 345: 路径 (8, 6, 5, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ345 : Fin 3 → Fin 1
s₃₆ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 346: 路径 (8, 6, 5, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ346 : Fin 3 → Fin 1
s₃₆ₗ346 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 347: 路径 (8, 6, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ347 : Fin 2 → Fin 1
s₃₆ₗ347 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 348: 路径 (8, 6, 5, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ348 : Fin 1 → Fin 3 → Trit
A₃₆ₗ348 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ348 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ348 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ348 fzero fzero = refl
orth₃₆ₗ348 fzero (fsuc fzero) = refl
orth₃₆ₗ348 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ348 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ348 = line-bound≡ B₃₆ A₃₆ₗ348 9 refl

--   叶 349: 路径 (8, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ349 : Fin 3 → Fin 1
s₃₆ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 350: 路径 (8, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ350 : Fin 3 → Fin 1
s₃₆ₗ350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 351: 路径 (8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ351 : Fin 3 → Fin 1
s₃₆ₗ351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 352: 路径 (8, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ352 : Fin 3 → Fin 1
s₃₆ₗ352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 353: 路径 (8, 6, 5, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ353 : Fin 1 → Fin 3 → Trit
A₃₆ₗ353 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ353 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ353 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ353 fzero fzero = refl
orth₃₆ₗ353 fzero (fsuc fzero) = refl
orth₃₆ₗ353 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ353 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ353 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ353 = line-bound≡ B₃₆ A₃₆ₗ353 9 refl

--   叶 354: 路径 (8, 6, 5, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ354 : Fin 1 → Fin 3 → Trit
A₃₆ₗ354 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ354 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ354 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ354 fzero fzero = refl
orth₃₆ₗ354 fzero (fsuc fzero) = refl
orth₃₆ₗ354 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ354 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ354 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ354 = line-bound≡ B₃₆ A₃₆ₗ354 9 refl

--   叶 355: 路径 (8, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ355 : Fin 2 → Fin 1
s₃₆ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 356: 路径 (8, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ356 : Fin 2 → Fin 1
s₃₆ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 357: 路径 (8, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ357 : Fin 2 → Fin 1
s₃₆ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 358: 路径 (8, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ358 : Fin 3 → Fin 1
s₃₆ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 359: 路径 (8, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ359 : Fin 3 → Fin 1
s₃₆ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 360: 路径 (8, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ360 : Fin 3 → Fin 1
s₃₆ₗ360 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 361: 路径 (8, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ361 : Fin 3 → Fin 1
s₃₆ₗ361 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 362: 路径 (8, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ362 : Fin 3 → Fin 1
s₃₆ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 363: 路径 (8, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ363 : Fin 3 → Fin 1
s₃₆ₗ363 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 364: 路径 (8, 7, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ364 : Fin 3 → Fin 1
s₃₆ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 365: 路径 (8, 7, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ365 : Fin 3 → Fin 1
s₃₆ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 366: 路径 (8, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ366 : Fin 2 → Fin 1
s₃₆ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 367: 路径 (8, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ367 : Fin 3 → Fin 1
s₃₆ₗ367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 368: 路径 (8, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ368 : Fin 3 → Fin 1
s₃₆ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 369: 路径 (8, 7, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ369 : Fin 3 → Fin 1
s₃₆ₗ369 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 370: 路径 (8, 7, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ370 : Fin 3 → Fin 1
s₃₆ₗ370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 371: 路径 (8, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ371 : Fin 3 → Fin 1
s₃₆ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 372: 路径 (8, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ372 : Fin 3 → Fin 1
s₃₆ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 373: 路径 (8, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ373 : Fin 3 → Fin 1
s₃₆ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 374: 路径 (8, 7, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ374 : Fin 3 → Fin 1
s₃₆ₗ374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 375: 路径 (8, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ375 : Fin 2 → Fin 1
s₃₆ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 376: 路径 (8, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ376 : Fin 2 → Fin 1
s₃₆ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 377: 路径 (8, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ377 : Fin 3 → Fin 1
s₃₆ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 378: 路径 (8, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ378 : Fin 3 → Fin 1
s₃₆ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 379: 路径 (8, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ379 : Fin 3 → Fin 1
s₃₆ₗ379 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 380: 路径 (8, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ380 : Fin 3 → Fin 1
s₃₆ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 381: 路径 (8, 7, 4, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ381 : Fin 1 → Fin 3 → Trit
A₃₆ₗ381 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ381 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ381 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ381 fzero fzero = refl
orth₃₆ₗ381 fzero (fsuc fzero) = refl
orth₃₆ₗ381 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ381 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ381 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ381 = line-bound≡ B₃₆ A₃₆ₗ381 9 refl

--   叶 382: 路径 (8, 7, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ382 : Fin 3 → Fin 1
s₃₆ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 383: 路径 (8, 7, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ383 : Fin 3 → Fin 1
s₃₆ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 384: 路径 (8, 7, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ384 : Fin 3 → Fin 1
s₃₆ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 385: 路径 (8, 7, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ385 : Fin 3 → Fin 1
s₃₆ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 386: 路径 (8, 7, 4, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ386 : Fin 1 → Fin 3 → Trit
A₃₆ₗ386 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ386 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ386 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ386 fzero fzero = refl
orth₃₆ₗ386 fzero (fsuc fzero) = refl
orth₃₆ₗ386 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ386 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ386 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ386 = line-bound≡ B₃₆ A₃₆ₗ386 9 refl

--   叶 387: 路径 (8, 7, 4, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ387 : Fin 2 → Fin 1
s₃₆ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 388: 路径 (8, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ388 : Fin 2 → Fin 1
s₃₆ₗ388 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 389: 路径 (8, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ389 : Fin 3 → Fin 1
s₃₆ₗ389 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 390: 路径 (8, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ390 : Fin 3 → Fin 1
s₃₆ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 391: 路径 (8, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ391 : Fin 3 → Fin 1
s₃₆ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 392: 路径 (8, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ392 : Fin 3 → Fin 1
s₃₆ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 393: 路径 (8, 7, 5, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ393 : Fin 3 → Fin 1
s₃₆ₗ393 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 394: 路径 (8, 7, 5, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ394 : Fin 3 → Fin 1
s₃₆ₗ394 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 395: 路径 (8, 7, 5, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ395 : Fin 3 → Fin 1
s₃₆ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 396: 路径 (8, 7, 5, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ396 : Fin 3 → Fin 1
s₃₆ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 397: 路径 (8, 7, 5, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ397 : Fin 2 → Fin 1
s₃₆ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 398: 路径 (8, 7, 5, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ398 : Fin 1 → Fin 3 → Trit
A₃₆ₗ398 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ398 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ398 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ398 fzero fzero = refl
orth₃₆ₗ398 fzero (fsuc fzero) = refl
orth₃₆ₗ398 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ398 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ398 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ398 = line-bound≡ B₃₆ A₃₆ₗ398 9 refl

--   叶 399: 路径 (8, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ399 : Fin 3 → Fin 1
s₃₆ₗ399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 400: 路径 (8, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ400 : Fin 3 → Fin 1
s₃₆ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 401: 路径 (8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ401 : Fin 3 → Fin 1
s₃₆ₗ401 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 402: 路径 (8, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ402 : Fin 3 → Fin 1
s₃₆ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 403: 路径 (8, 7, 5, 4, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ403 : Fin 1 → Fin 3 → Trit
A₃₆ₗ403 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ403 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ403 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ403 fzero fzero = refl
orth₃₆ₗ403 fzero (fsuc fzero) = refl
orth₃₆ₗ403 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ403 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ403 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ403 = line-bound≡ B₃₆ A₃₆ₗ403 9 refl

--   叶 404: 路径 (8, 7, 5, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ404 : Fin 1 → Fin 3 → Trit
A₃₆ₗ404 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ404 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ404 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ404 fzero fzero = refl
orth₃₆ₗ404 fzero (fsuc fzero) = refl
orth₃₆ₗ404 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ404 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ404 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ404 = line-bound≡ B₃₆ A₃₆ₗ404 9 refl

--   叶 405: 路径 (8, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ405 : Fin 2 → Fin 1
s₃₆ₗ405 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 406: 路径 (8, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ406 : Fin 2 → Fin 1
s₃₆ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 407: 路径 (8, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ407 : Fin 3 → Fin 1
s₃₆ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 408: 路径 (8, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ408 : Fin 3 → Fin 1
s₃₆ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 409: 路径 (8, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ409 : Fin 3 → Fin 1
s₃₆ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 410: 路径 (8, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ410 : Fin 3 → Fin 1
s₃₆ₗ410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 411: 路径 (8, 7, 6, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ411 : Fin 1 → Fin 3 → Trit
A₃₆ₗ411 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ411 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ411 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ411 fzero fzero = refl
orth₃₆ₗ411 fzero (fsuc fzero) = refl
orth₃₆ₗ411 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ411 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ411 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ411 = line-bound≡ B₃₆ A₃₆ₗ411 9 refl

--   叶 412: 路径 (8, 7, 6, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ412 : Fin 1 → Fin 3 → Trit
A₃₆ₗ412 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ412 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ412 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ412 fzero fzero = refl
orth₃₆ₗ412 fzero (fsuc fzero) = refl
orth₃₆ₗ412 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ412 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ412 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ412 = line-bound≡ B₃₆ A₃₆ₗ412 9 refl

--   叶 413: 路径 (8, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ413 : Fin 3 → Fin 1
s₃₆ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 414: 路径 (8, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ414 : Fin 3 → Fin 1
s₃₆ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 415: 路径 (8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ415 : Fin 3 → Fin 1
s₃₆ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 416: 路径 (8, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ416 : Fin 3 → Fin 1
s₃₆ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 417: 路径 (8, 7, 6, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ417 : Fin 1 → Fin 3 → Trit
A₃₆ₗ417 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ417 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ417 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ417 fzero fzero = refl
orth₃₆ₗ417 fzero (fsuc fzero) = refl
orth₃₆ₗ417 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ417 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ417 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ417 = line-bound≡ B₃₆ A₃₆ₗ417 9 refl

--   叶 418: 路径 (8, 7, 6, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ418 : Fin 1 → Fin 3 → Trit
A₃₆ₗ418 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ418 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ418 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ418 fzero fzero = refl
orth₃₆ₗ418 fzero (fsuc fzero) = refl
orth₃₆ₗ418 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ418 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ418 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ418 = line-bound≡ B₃₆ A₃₆ₗ418 9 refl

--   叶 419: 路径 (8, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ419 : Fin 2 → Fin 1
s₃₆ₗ419 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 420: 路径 (8, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ420 : Fin 3 → Fin 1
s₃₆ₗ420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 421: 路径 (8, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ421 : Fin 3 → Fin 1
s₃₆ₗ421 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 422: 路径 (8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ422 : Fin 3 → Fin 1
s₃₆ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (8, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ423 : Fin 3 → Fin 1
s₃₆ₗ423 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 424: 路径 (8, 7, 6, 5, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ424 : Fin 1 → Fin 3 → Trit
A₃₆ₗ424 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ424 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ424 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ424 fzero fzero = refl
orth₃₆ₗ424 fzero (fsuc fzero) = refl
orth₃₆ₗ424 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ424 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ424 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ424 = line-bound≡ B₃₆ A₃₆ₗ424 9 refl

--   叶 425: 路径 (8, 7, 6, 5, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ425 : Fin 1 → Fin 3 → Trit
A₃₆ₗ425 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ425 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ425 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ425 fzero fzero = refl
orth₃₆ₗ425 fzero (fsuc fzero) = refl
orth₃₆ₗ425 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ425 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ425 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ425 = line-bound≡ B₃₆ A₃₆ₗ425 9 refl

--   叶 426: 路径 (8, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ426 : Fin 3 → Fin 1
s₃₆ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 427: 路径 (8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ427 : Fin 3 → Fin 1
s₃₆ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 428: 路径 (8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ428 : Fin 3 → Fin 1
s₃₆ₗ428 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 429: 路径 (8, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ429 : Fin 3 → Fin 1
s₃₆ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (8, 7, 6, 5, 4, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ430 : Fin 1 → Fin 3 → Trit
A₃₆ₗ430 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ430 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ430 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ430 fzero fzero = refl
orth₃₆ₗ430 fzero (fsuc fzero) = refl
orth₃₆ₗ430 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ430 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ430 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ430 = line-bound≡ B₃₆ A₃₆ₗ430 9 refl

--   叶 431: 路径 (8, 7, 6, 5, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ431 : Fin 1 → Fin 3 → Trit
A₃₆ₗ431 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ431 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ431 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ431 fzero fzero = refl
orth₃₆ₗ431 fzero (fsuc fzero) = refl
orth₃₆ₗ431 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ431 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ431 = line-bound≡ B₃₆ A₃₆ₗ431 9 refl

--   叶 432: 路径 (8, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ432 : Fin 2 → Fin 1
s₃₆ₗ432 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 433: 路径 (8, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ433 : Fin 2 → Fin 1
s₃₆ₗ433 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 434: 路径 (8, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ434 : Fin 2 → Fin 1
s₃₆ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 435: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ435 : Fin 2 → Fin 1
s₃₆ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 436: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ436 : Fin 2 → Fin 1
s₃₆ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₈ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
sub₃₆k₀t₈ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ433 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ432 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ431 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ431 9 hyp₃₆ₗ431 ≤-refl
                 , leaf 1 3 A₃₆ₗ430 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ430 9 hyp₃₆ₗ430 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ428 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ425 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ425 9 hyp₃₆ₗ425 ≤-refl
              , leaf 1 3 A₃₆ₗ424 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ424 9 hyp₃₆ₗ424 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ423 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ421 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ419 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ418 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ418 9 hyp₃₆ₗ418 ≤-refl
              , leaf 1 3 A₃₆ₗ417 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ417 9 hyp₃₆ₗ417 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ412 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ412 9 hyp₃₆ₗ412 ≤-refl
           , leaf 1 3 A₃₆ₗ411 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ411 9 hyp₃₆ₗ411 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ405 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ404 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ404 9 hyp₃₆ₗ404 ≤-refl
              , leaf 1 3 A₃₆ₗ403 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ403 9 hyp₃₆ₗ403 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ401 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ398 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ398 9 hyp₃₆ₗ398 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ394 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ393 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ389 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ388 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ386 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ386 9 hyp₃₆ₗ386 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ381 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ381 9 hyp₃₆ₗ381 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ379 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ369 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ363 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ361 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ360 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ354 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ354 9 hyp₃₆ₗ354 ≤-refl
              , leaf 1 3 A₃₆ₗ353 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ353 9 hyp₃₆ₗ353 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ348 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ348 9 hyp₃₆ₗ348 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ347 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ346 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ337 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ337 9 hyp₃₆ₗ337 ≤-refl
           , leaf 1 3 A₃₆ₗ336 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ336 9 hyp₃₆ₗ336 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ331 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ331 9 hyp₃₆ₗ331 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ318 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ318 9 hyp₃₆ₗ318 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ313 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ313 9 hyp₃₆ₗ313 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ296 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ289 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ287 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ287 9 hyp₃₆ₗ287 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ282 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ282 9 hyp₃₆ₗ282 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ276 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 9: 路径 (9), 325 片叶子
--   叶 437: 路径 (9, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ437 : Fin 3 → Fin 1
s₃₆ₗ437 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 438: 路径 (9, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ438 : Fin 3 → Fin 1
s₃₆ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 439: 路径 (9, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ439 : Fin 3 → Fin 1
s₃₆ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 440: 路径 (9, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ440 : Fin 3 → Fin 1
s₃₆ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 441: 路径 (9, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ441 : Fin 3 → Fin 1
s₃₆ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 442: 路径 (9, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ442 : Fin 3 → Fin 1
s₃₆ₗ442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 443: 路径 (9, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ443 : Fin 3 → Fin 1
s₃₆ₗ443 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 444: 路径 (9, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ444 : Fin 3 → Fin 1
s₃₆ₗ444 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 445: 路径 (9, 2, 2), 选格 [1, 2], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ445 : Fin 2 → Fin 1
s₃₆ₗ445 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 446: 路径 (9, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ446 : Fin 3 → Fin 1
s₃₆ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 447: 路径 (9, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ447 : Fin 3 → Fin 1
s₃₆ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 448: 路径 (9, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ448 : Fin 3 → Fin 1
s₃₆ₗ448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 449: 路径 (9, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ449 : Fin 3 → Fin 1
s₃₆ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (9, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ450 : Fin 3 → Fin 1
s₃₆ₗ450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 451: 路径 (9, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ451 : Fin 3 → Fin 1
s₃₆ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 452: 路径 (9, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ452 : Fin 3 → Fin 1
s₃₆ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 453: 路径 (9, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ453 : Fin 3 → Fin 1
s₃₆ₗ453 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 454: 路径 (9, 3, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ454 : Fin 2 → Fin 1
s₃₆ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 455: 路径 (9, 3, 3), 选格 [1, 2], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ455 : Fin 2 → Fin 1
s₃₆ₗ455 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 456: 路径 (9, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ456 : Fin 3 → Fin 1
s₃₆ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 457: 路径 (9, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ457 : Fin 3 → Fin 1
s₃₆ₗ457 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 458: 路径 (9, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ458 : Fin 3 → Fin 1
s₃₆ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 459: 路径 (9, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ459 : Fin 3 → Fin 1
s₃₆ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 460: 路径 (9, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ460 : Fin 3 → Fin 1
s₃₆ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 461: 路径 (9, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ461 : Fin 3 → Fin 1
s₃₆ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 462: 路径 (9, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ462 : Fin 3 → Fin 1
s₃₆ₗ462 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 463: 路径 (9, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ463 : Fin 3 → Fin 1
s₃₆ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 464: 路径 (9, 4, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ464 : Fin 2 → Fin 1
s₃₆ₗ464 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 465: 路径 (9, 4, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ465 : Fin 1 → Fin 3 → Trit
A₃₆ₗ465 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ465 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ465 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ465 fzero fzero = refl
orth₃₆ₗ465 fzero (fsuc fzero) = refl
orth₃₆ₗ465 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ465 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ465 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ465 = line-bound≡ B₃₆ A₃₆ₗ465 9 refl

--   叶 466: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ466 : Fin 2 → Fin 1
s₃₆ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 467: 路径 (9, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ467 : Fin 3 → Fin 1
s₃₆ₗ467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 468: 路径 (9, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ468 : Fin 3 → Fin 1
s₃₆ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 469: 路径 (9, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ469 : Fin 3 → Fin 1
s₃₆ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 470: 路径 (9, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ470 : Fin 3 → Fin 1
s₃₆ₗ470 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 471: 路径 (9, 5, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ471 : Fin 1 → Fin 3 → Trit
A₃₆ₗ471 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ471 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ471 c k) ⊗ (ω₃₆ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ471 fzero fzero = refl
orth₃₆ₗ471 fzero (fsuc fzero) = refl
orth₃₆ₗ471 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ471 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ471 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ471 = line-bound≡ B₃₆ A₃₆ₗ471 9 refl

--   叶 472: 路径 (9, 5, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ472 : Fin 3 → Fin 1
s₃₆ₗ472 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 473: 路径 (9, 5, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ473 : Fin 3 → Fin 1
s₃₆ₗ473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 474: 路径 (9, 5, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ474 : Fin 3 → Fin 1
s₃₆ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (9, 5, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ475 : Fin 3 → Fin 1
s₃₆ₗ475 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 476: 路径 (9, 5, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ476 : Fin 1 → Fin 3 → Trit
A₃₆ₗ476 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ476 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ476 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ476 fzero fzero = refl
orth₃₆ₗ476 fzero (fsuc fzero) = refl
orth₃₆ₗ476 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ476 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ476 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ476 = line-bound≡ B₃₆ A₃₆ₗ476 9 refl

--   叶 477: 路径 (9, 5, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ477 : Fin 2 → Fin 1
s₃₆ₗ477 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 478: 路径 (9, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ478 : Fin 3 → Fin 1
s₃₆ₗ478 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 479: 路径 (9, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ479 : Fin 3 → Fin 1
s₃₆ₗ479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 480: 路径 (9, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ480 : Fin 3 → Fin 1
s₃₆ₗ480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 481: 路径 (9, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ481 : Fin 3 → Fin 1
s₃₆ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 482: 路径 (9, 5, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ482 : Fin 1 → Fin 3 → Trit
A₃₆ₗ482 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ482 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ482 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ482 fzero fzero = refl
orth₃₆ₗ482 fzero (fsuc fzero) = refl
orth₃₆ₗ482 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ482 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ482 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ482 = line-bound≡ B₃₆ A₃₆ₗ482 9 refl

--   叶 483: 路径 (9, 5, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ483 : Fin 1 → Fin 3 → Trit
A₃₆ₗ483 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ483 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ483 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ483 fzero fzero = refl
orth₃₆ₗ483 fzero (fsuc fzero) = refl
orth₃₆ₗ483 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ483 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ483 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ483 = line-bound≡ B₃₆ A₃₆ₗ483 9 refl

--   叶 484: 路径 (9, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ484 : Fin 2 → Fin 1
s₃₆ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 485: 路径 (9, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ485 : Fin 2 → Fin 1
s₃₆ₗ485 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 486: 路径 (9, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ486 : Fin 3 → Fin 1
s₃₆ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 487: 路径 (9, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ487 : Fin 3 → Fin 1
s₃₆ₗ487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 488: 路径 (9, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ488 : Fin 3 → Fin 1
s₃₆ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 489: 路径 (9, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ489 : Fin 3 → Fin 1
s₃₆ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 490: 路径 (9, 6, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ490 : Fin 3 → Fin 1
s₃₆ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 491: 路径 (9, 6, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ491 : Fin 3 → Fin 1
s₃₆ₗ491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 492: 路径 (9, 6, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ492 : Fin 3 → Fin 1
s₃₆ₗ492 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 493: 路径 (9, 6, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ493 : Fin 3 → Fin 1
s₃₆ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 494: 路径 (9, 6, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ494 : Fin 2 → Fin 1
s₃₆ₗ494 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 495: 路径 (9, 6, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ495 : Fin 3 → Fin 1
s₃₆ₗ495 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 496: 路径 (9, 6, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ496 : Fin 3 → Fin 1
s₃₆ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 497: 路径 (9, 6, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ497 : Fin 3 → Fin 1
s₃₆ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 498: 路径 (9, 6, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ498 : Fin 3 → Fin 1
s₃₆ₗ498 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 499: 路径 (9, 6, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ499 : Fin 3 → Fin 1
s₃₆ₗ499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 500: 路径 (9, 6, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ500 : Fin 3 → Fin 1
s₃₆ₗ500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 501: 路径 (9, 6, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ501 : Fin 3 → Fin 1
s₃₆ₗ501 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 502: 路径 (9, 6, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ502 : Fin 3 → Fin 1
s₃₆ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 503: 路径 (9, 6, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ503 : Fin 2 → Fin 1
s₃₆ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 504: 路径 (9, 6, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ504 : Fin 2 → Fin 1
s₃₆ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 505: 路径 (9, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ505 : Fin 3 → Fin 1
s₃₆ₗ505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 506: 路径 (9, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ506 : Fin 3 → Fin 1
s₃₆ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 507: 路径 (9, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ507 : Fin 3 → Fin 1
s₃₆ₗ507 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 508: 路径 (9, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ508 : Fin 3 → Fin 1
s₃₆ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 509: 路径 (9, 6, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ509 : Fin 3 → Fin 1
s₃₆ₗ509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 510: 路径 (9, 6, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ510 : Fin 3 → Fin 1
s₃₆ₗ510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 511: 路径 (9, 6, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ511 : Fin 3 → Fin 1
s₃₆ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 512: 路径 (9, 6, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ512 : Fin 3 → Fin 1
s₃₆ₗ512 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 513: 路径 (9, 6, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ513 : Fin 2 → Fin 1
s₃₆ₗ513 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 514: 路径 (9, 6, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ514 : Fin 1 → Fin 3 → Trit
A₃₆ₗ514 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ514 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ514 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ514 fzero fzero = refl
orth₃₆ₗ514 fzero (fsuc fzero) = refl
orth₃₆ₗ514 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ514 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ514 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ514 = line-bound≡ B₃₆ A₃₆ₗ514 9 refl

--   叶 515: 路径 (9, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ515 : Fin 2 → Fin 1
s₃₆ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 516: 路径 (9, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ516 : Fin 3 → Fin 1
s₃₆ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 517: 路径 (9, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ517 : Fin 3 → Fin 1
s₃₆ₗ517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 518: 路径 (9, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ518 : Fin 3 → Fin 1
s₃₆ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 519: 路径 (9, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ519 : Fin 3 → Fin 1
s₃₆ₗ519 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 520: 路径 (9, 6, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ520 : Fin 1 → Fin 3 → Trit
A₃₆ₗ520 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ520 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ520 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ520 fzero fzero = refl
orth₃₆ₗ520 fzero (fsuc fzero) = refl
orth₃₆ₗ520 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ520 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ520 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ520 = line-bound≡ B₃₆ A₃₆ₗ520 9 refl

--   叶 521: 路径 (9, 6, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ521 : Fin 3 → Fin 1
s₃₆ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 522: 路径 (9, 6, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ522 : Fin 3 → Fin 1
s₃₆ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 523: 路径 (9, 6, 5, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ523 : Fin 3 → Fin 1
s₃₆ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 524: 路径 (9, 6, 5, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ524 : Fin 3 → Fin 1
s₃₆ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 525: 路径 (9, 6, 5, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ525 : Fin 1 → Fin 3 → Trit
A₃₆ₗ525 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ525 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ525 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ525 fzero fzero = refl
orth₃₆ₗ525 fzero (fsuc fzero) = refl
orth₃₆ₗ525 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ525 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ525 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ525 = line-bound≡ B₃₆ A₃₆ₗ525 9 refl

--   叶 526: 路径 (9, 6, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ526 : Fin 2 → Fin 1
s₃₆ₗ526 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 527: 路径 (9, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ527 : Fin 3 → Fin 1
s₃₆ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 528: 路径 (9, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ528 : Fin 3 → Fin 1
s₃₆ₗ528 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 529: 路径 (9, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ529 : Fin 3 → Fin 1
s₃₆ₗ529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 530: 路径 (9, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ530 : Fin 3 → Fin 1
s₃₆ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 531: 路径 (9, 6, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ531 : Fin 1 → Fin 3 → Trit
A₃₆ₗ531 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ531 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ531 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ531 fzero fzero = refl
orth₃₆ₗ531 fzero (fsuc fzero) = refl
orth₃₆ₗ531 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ531 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ531 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ531 = line-bound≡ B₃₆ A₃₆ₗ531 9 refl

--   叶 532: 路径 (9, 6, 5, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ532 : Fin 1 → Fin 3 → Trit
A₃₆ₗ532 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ532 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ532 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ532 fzero fzero = refl
orth₃₆ₗ532 fzero (fsuc fzero) = refl
orth₃₆ₗ532 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ532 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ532 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ532 = line-bound≡ B₃₆ A₃₆ₗ532 9 refl

--   叶 533: 路径 (9, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ533 : Fin 2 → Fin 1
s₃₆ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 534: 路径 (9, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ534 : Fin 2 → Fin 1
s₃₆ₗ534 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 535: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ535 : Fin 2 → Fin 1
s₃₆ₗ535 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 536: 路径 (9, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ536 : Fin 3 → Fin 1
s₃₆ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 537: 路径 (9, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ537 : Fin 3 → Fin 1
s₃₆ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 538: 路径 (9, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ538 : Fin 3 → Fin 1
s₃₆ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 539: 路径 (9, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ539 : Fin 3 → Fin 1
s₃₆ₗ539 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 540: 路径 (9, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ540 : Fin 3 → Fin 1
s₃₆ₗ540 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 541: 路径 (9, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ541 : Fin 3 → Fin 1
s₃₆ₗ541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 542: 路径 (9, 7, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ542 : Fin 3 → Fin 1
s₃₆ₗ542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 543: 路径 (9, 7, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ543 : Fin 3 → Fin 1
s₃₆ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 544: 路径 (9, 7, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ544 : Fin 2 → Fin 1
s₃₆ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 545: 路径 (9, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ545 : Fin 3 → Fin 1
s₃₆ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 546: 路径 (9, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ546 : Fin 3 → Fin 1
s₃₆ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 547: 路径 (9, 7, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ547 : Fin 3 → Fin 1
s₃₆ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 548: 路径 (9, 7, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ548 : Fin 3 → Fin 1
s₃₆ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 549: 路径 (9, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ549 : Fin 3 → Fin 1
s₃₆ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 550: 路径 (9, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ550 : Fin 3 → Fin 1
s₃₆ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 551: 路径 (9, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ551 : Fin 3 → Fin 1
s₃₆ₗ551 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 552: 路径 (9, 7, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ552 : Fin 3 → Fin 1
s₃₆ₗ552 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 553: 路径 (9, 7, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ553 : Fin 2 → Fin 1
s₃₆ₗ553 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 554: 路径 (9, 7, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ554 : Fin 2 → Fin 1
s₃₆ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 555: 路径 (9, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ555 : Fin 3 → Fin 1
s₃₆ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 556: 路径 (9, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ556 : Fin 3 → Fin 1
s₃₆ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 557: 路径 (9, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ557 : Fin 3 → Fin 1
s₃₆ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 558: 路径 (9, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ558 : Fin 3 → Fin 1
s₃₆ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 559: 路径 (9, 7, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ559 : Fin 3 → Fin 1
s₃₆ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 560: 路径 (9, 7, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ560 : Fin 3 → Fin 1
s₃₆ₗ560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 561: 路径 (9, 7, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ561 : Fin 3 → Fin 1
s₃₆ₗ561 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 562: 路径 (9, 7, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ562 : Fin 3 → Fin 1
s₃₆ₗ562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 563: 路径 (9, 7, 4, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ563 : Fin 2 → Fin 1
s₃₆ₗ563 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 564: 路径 (9, 7, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ564 : Fin 1 → Fin 3 → Trit
A₃₆ₗ564 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ564 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ564 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ564 fzero fzero = refl
orth₃₆ₗ564 fzero (fsuc fzero) = refl
orth₃₆ₗ564 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ564 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ564 = line-bound≡ B₃₆ A₃₆ₗ564 9 refl

--   叶 565: 路径 (9, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ565 : Fin 2 → Fin 1
s₃₆ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 566: 路径 (9, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ566 : Fin 3 → Fin 1
s₃₆ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 567: 路径 (9, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ567 : Fin 3 → Fin 1
s₃₆ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 568: 路径 (9, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ568 : Fin 3 → Fin 1
s₃₆ₗ568 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 569: 路径 (9, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ569 : Fin 3 → Fin 1
s₃₆ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 570: 路径 (9, 7, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ570 : Fin 1 → Fin 3 → Trit
A₃₆ₗ570 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ570 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ570 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ570 fzero fzero = refl
orth₃₆ₗ570 fzero (fsuc fzero) = refl
orth₃₆ₗ570 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ570 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ570 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ570 = line-bound≡ B₃₆ A₃₆ₗ570 9 refl

--   叶 571: 路径 (9, 7, 5, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ571 : Fin 1 → Fin 3 → Trit
A₃₆ₗ571 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ571 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ571 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ571 fzero fzero = refl
orth₃₆ₗ571 fzero (fsuc fzero) = refl
orth₃₆ₗ571 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ571 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ571 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ571 = line-bound≡ B₃₆ A₃₆ₗ571 9 refl

--   叶 572: 路径 (9, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ572 : Fin 3 → Fin 1
s₃₆ₗ572 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 573: 路径 (9, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ573 : Fin 3 → Fin 1
s₃₆ₗ573 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 574: 路径 (9, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ574 : Fin 3 → Fin 1
s₃₆ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 575: 路径 (9, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ575 : Fin 3 → Fin 1
s₃₆ₗ575 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 576: 路径 (9, 7, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ576 : Fin 1 → Fin 3 → Trit
A₃₆ₗ576 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ576 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ576 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ576 fzero fzero = refl
orth₃₆ₗ576 fzero (fsuc fzero) = refl
orth₃₆ₗ576 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ576 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ576 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ576 = line-bound≡ B₃₆ A₃₆ₗ576 9 refl

--   叶 577: 路径 (9, 7, 5, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ577 : Fin 1 → Fin 3 → Trit
A₃₆ₗ577 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ577 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ577 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ577 fzero fzero = refl
orth₃₆ₗ577 fzero (fsuc fzero) = refl
orth₃₆ₗ577 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ577 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ577 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ577 = line-bound≡ B₃₆ A₃₆ₗ577 9 refl

--   叶 578: 路径 (9, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ578 : Fin 2 → Fin 1
s₃₆ₗ578 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 579: 路径 (9, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ579 : Fin 2 → Fin 1
s₃₆ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 580: 路径 (9, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ580 : Fin 3 → Fin 1
s₃₆ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 581: 路径 (9, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ581 : Fin 3 → Fin 1
s₃₆ₗ581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 582: 路径 (9, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ582 : Fin 3 → Fin 1
s₃₆ₗ582 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 583: 路径 (9, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ583 : Fin 3 → Fin 1
s₃₆ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 584: 路径 (9, 7, 6, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ584 : Fin 1 → Fin 3 → Trit
A₃₆ₗ584 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ584 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ584 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ584 fzero fzero = refl
orth₃₆ₗ584 fzero (fsuc fzero) = refl
orth₃₆ₗ584 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ584 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ584 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ584 = line-bound≡ B₃₆ A₃₆ₗ584 9 refl

--   叶 585: 路径 (9, 7, 6, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ585 : Fin 3 → Fin 1
s₃₆ₗ585 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 586: 路径 (9, 7, 6, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ586 : Fin 3 → Fin 1
s₃₆ₗ586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 587: 路径 (9, 7, 6, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ587 : Fin 3 → Fin 1
s₃₆ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 588: 路径 (9, 7, 6, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ588 : Fin 3 → Fin 1
s₃₆ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 589: 路径 (9, 7, 6, 3, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ589 : Fin 1 → Fin 3 → Trit
A₃₆ₗ589 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ589 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ589 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ589 fzero fzero = refl
orth₃₆ₗ589 fzero (fsuc fzero) = refl
orth₃₆ₗ589 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ589 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ589 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ589 = line-bound≡ B₃₆ A₃₆ₗ589 9 refl

--   叶 590: 路径 (9, 7, 6, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ590 : Fin 2 → Fin 1
s₃₆ₗ590 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 591: 路径 (9, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ591 : Fin 3 → Fin 1
s₃₆ₗ591 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 592: 路径 (9, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ592 : Fin 3 → Fin 1
s₃₆ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 593: 路径 (9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ593 : Fin 3 → Fin 1
s₃₆ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 594: 路径 (9, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ594 : Fin 3 → Fin 1
s₃₆ₗ594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 595: 路径 (9, 7, 6, 4, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ595 : Fin 1 → Fin 3 → Trit
A₃₆ₗ595 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ595 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ595 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ595 fzero fzero = refl
orth₃₆ₗ595 fzero (fsuc fzero) = refl
orth₃₆ₗ595 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ595 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ595 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ595 = line-bound≡ B₃₆ A₃₆ₗ595 9 refl

--   叶 596: 路径 (9, 7, 6, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ596 : Fin 1 → Fin 3 → Trit
A₃₆ₗ596 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ596 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ596 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ596 fzero fzero = refl
orth₃₆ₗ596 fzero (fsuc fzero) = refl
orth₃₆ₗ596 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ596 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ596 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ596 = line-bound≡ B₃₆ A₃₆ₗ596 9 refl

--   叶 597: 路径 (9, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ597 : Fin 2 → Fin 1
s₃₆ₗ597 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 598: 路径 (9, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ598 : Fin 3 → Fin 1
s₃₆ₗ598 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 599: 路径 (9, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ599 : Fin 3 → Fin 1
s₃₆ₗ599 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 600: 路径 (9, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ600 : Fin 3 → Fin 1
s₃₆ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 601: 路径 (9, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ601 : Fin 3 → Fin 1
s₃₆ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 602: 路径 (9, 7, 6, 5, 2), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ602 : Fin 1 → Fin 3 → Trit
A₃₆ₗ602 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ602 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ602 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ602 fzero fzero = refl
orth₃₆ₗ602 fzero (fsuc fzero) = refl
orth₃₆ₗ602 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ602 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ602 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ602 = line-bound≡ B₃₆ A₃₆ₗ602 9 refl

--   叶 603: 路径 (9, 7, 6, 5, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ603 : Fin 1 → Fin 3 → Trit
A₃₆ₗ603 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ603 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ603 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ603 fzero fzero = refl
orth₃₆ₗ603 fzero (fsuc fzero) = refl
orth₃₆ₗ603 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ603 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ603 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ603 = line-bound≡ B₃₆ A₃₆ₗ603 9 refl

--   叶 604: 路径 (9, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ604 : Fin 3 → Fin 1
s₃₆ₗ604 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 605: 路径 (9, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ605 : Fin 3 → Fin 1
s₃₆ₗ605 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 606: 路径 (9, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ606 : Fin 3 → Fin 1
s₃₆ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (9, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ607 : Fin 3 → Fin 1
s₃₆ₗ607 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 608: 路径 (9, 7, 6, 5, 4, 2), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ608 : Fin 1 → Fin 3 → Trit
A₃₆ₗ608 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ608 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ608 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ608 fzero fzero = refl
orth₃₆ₗ608 fzero (fsuc fzero) = refl
orth₃₆ₗ608 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ608 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ608 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ608 = line-bound≡ B₃₆ A₃₆ₗ608 9 refl

--   叶 609: 路径 (9, 7, 6, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ609 : Fin 1 → Fin 3 → Trit
A₃₆ₗ609 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ609 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ609 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ609 fzero fzero = refl
orth₃₆ₗ609 fzero (fsuc fzero) = refl
orth₃₆ₗ609 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ609 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ609 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ609 = line-bound≡ B₃₆ A₃₆ₗ609 9 refl

--   叶 610: 路径 (9, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ610 : Fin 2 → Fin 1
s₃₆ₗ610 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 611: 路径 (9, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ611 : Fin 2 → Fin 1
s₃₆ₗ611 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 612: 路径 (9, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ612 : Fin 2 → Fin 1
s₃₆ₗ612 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 613: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ613 : Fin 2 → Fin 1
s₃₆ₗ613 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 614: 路径 (9, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ614 : Fin 3 → Fin 1
s₃₆ₗ614 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 615: 路径 (9, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ615 : Fin 3 → Fin 1
s₃₆ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 616: 路径 (9, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ616 : Fin 3 → Fin 1
s₃₆ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 617: 路径 (9, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ617 : Fin 3 → Fin 1
s₃₆ₗ617 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 618: 路径 (9, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ618 : Fin 3 → Fin 1
s₃₆ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 619: 路径 (9, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ619 : Fin 3 → Fin 1
s₃₆ₗ619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 620: 路径 (9, 8, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ620 : Fin 3 → Fin 1
s₃₆ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 621: 路径 (9, 8, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ621 : Fin 3 → Fin 1
s₃₆ₗ621 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 622: 路径 (9, 8, 2, 2), 选格 [2, 3], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ622 : Fin 2 → Fin 1
s₃₆ₗ622 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 623: 路径 (9, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ623 : Fin 3 → Fin 1
s₃₆ₗ623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 624: 路径 (9, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ624 : Fin 3 → Fin 1
s₃₆ₗ624 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 625: 路径 (9, 8, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ625 : Fin 3 → Fin 1
s₃₆ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 626: 路径 (9, 8, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ626 : Fin 3 → Fin 1
s₃₆ₗ626 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 627: 路径 (9, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ627 : Fin 3 → Fin 1
s₃₆ₗ627 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 628: 路径 (9, 8, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ628 : Fin 3 → Fin 1
s₃₆ₗ628 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 629: 路径 (9, 8, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ629 : Fin 3 → Fin 1
s₃₆ₗ629 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 630: 路径 (9, 8, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ630 : Fin 3 → Fin 1
s₃₆ₗ630 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 631: 路径 (9, 8, 3, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ631 : Fin 2 → Fin 1
s₃₆ₗ631 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 632: 路径 (9, 8, 3, 3), 选格 [2, 3], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ632 : Fin 2 → Fin 1
s₃₆ₗ632 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 633: 路径 (9, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ633 : Fin 3 → Fin 1
s₃₆ₗ633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 634: 路径 (9, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ634 : Fin 3 → Fin 1
s₃₆ₗ634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 635: 路径 (9, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ635 : Fin 3 → Fin 1
s₃₆ₗ635 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 636: 路径 (9, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ636 : Fin 3 → Fin 1
s₃₆ₗ636 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 637: 路径 (9, 8, 4, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ637 : Fin 1 → Fin 3 → Trit
A₃₆ₗ637 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ637 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ637 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ637 fzero fzero = refl
orth₃₆ₗ637 fzero (fsuc fzero) = refl
orth₃₆ₗ637 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ637 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ637 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ637 = line-bound≡ B₃₆ A₃₆ₗ637 9 refl

--   叶 638: 路径 (9, 8, 4, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ638 : Fin 1 → Fin 3 → Trit
A₃₆ₗ638 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ638 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ638 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ638 fzero fzero = refl
orth₃₆ₗ638 fzero (fsuc fzero) = refl
orth₃₆ₗ638 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ638 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ638 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ638 = line-bound≡ B₃₆ A₃₆ₗ638 9 refl

--   叶 639: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ639 : Fin 2 → Fin 1
s₃₆ₗ639 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 640: 路径 (9, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ640 : Fin 3 → Fin 1
s₃₆ₗ640 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 641: 路径 (9, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ641 : Fin 3 → Fin 1
s₃₆ₗ641 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 642: 路径 (9, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ642 : Fin 3 → Fin 1
s₃₆ₗ642 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 643: 路径 (9, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ643 : Fin 3 → Fin 1
s₃₆ₗ643 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 644: 路径 (9, 8, 5, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ644 : Fin 1 → Fin 3 → Trit
A₃₆ₗ644 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ644 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ644 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ644 fzero fzero = refl
orth₃₆ₗ644 fzero (fsuc fzero) = refl
orth₃₆ₗ644 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ644 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ644 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ644 = line-bound≡ B₃₆ A₃₆ₗ644 9 refl

--   叶 645: 路径 (9, 8, 5, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ645 : Fin 3 → Fin 1
s₃₆ₗ645 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 646: 路径 (9, 8, 5, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ646 : Fin 3 → Fin 1
s₃₆ₗ646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 647: 路径 (9, 8, 5, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ647 : Fin 3 → Fin 1
s₃₆ₗ647 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 648: 路径 (9, 8, 5, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ648 : Fin 3 → Fin 1
s₃₆ₗ648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 649: 路径 (9, 8, 5, 3, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ649 : Fin 1 → Fin 3 → Trit
A₃₆ₗ649 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ649 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ649 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ649 fzero fzero = refl
orth₃₆ₗ649 fzero (fsuc fzero) = refl
orth₃₆ₗ649 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ649 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ649 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ649 = line-bound≡ B₃₆ A₃₆ₗ649 9 refl

--   叶 650: 路径 (9, 8, 5, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ650 : Fin 2 → Fin 1
s₃₆ₗ650 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 651: 路径 (9, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ651 : Fin 3 → Fin 1
s₃₆ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 652: 路径 (9, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ652 : Fin 3 → Fin 1
s₃₆ₗ652 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 653: 路径 (9, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ653 : Fin 3 → Fin 1
s₃₆ₗ653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 654: 路径 (9, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ654 : Fin 3 → Fin 1
s₃₆ₗ654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 655: 路径 (9, 8, 5, 4, 2), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ655 : Fin 1 → Fin 3 → Trit
A₃₆ₗ655 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ655 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ655 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ655 fzero fzero = refl
orth₃₆ₗ655 fzero (fsuc fzero) = refl
orth₃₆ₗ655 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ655 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ655 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ655 = line-bound≡ B₃₆ A₃₆ₗ655 9 refl

--   叶 656: 路径 (9, 8, 5, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ656 : Fin 1 → Fin 3 → Trit
A₃₆ₗ656 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ656 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ656 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ656 fzero fzero = refl
orth₃₆ₗ656 fzero (fsuc fzero) = refl
orth₃₆ₗ656 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ656 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ656 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ656 = line-bound≡ B₃₆ A₃₆ₗ656 9 refl

--   叶 657: 路径 (9, 8, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ657 : Fin 2 → Fin 1
s₃₆ₗ657 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 658: 路径 (9, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ658 : Fin 2 → Fin 1
s₃₆ₗ658 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 659: 路径 (9, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ659 : Fin 3 → Fin 1
s₃₆ₗ659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 660: 路径 (9, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ660 : Fin 3 → Fin 1
s₃₆ₗ660 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 661: 路径 (9, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ661 : Fin 3 → Fin 1
s₃₆ₗ661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 662: 路径 (9, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ662 : Fin 3 → Fin 1
s₃₆ₗ662 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 663: 路径 (9, 8, 6, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ663 : Fin 3 → Fin 1
s₃₆ₗ663 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 664: 路径 (9, 8, 6, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ664 : Fin 3 → Fin 1
s₃₆ₗ664 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 665: 路径 (9, 8, 6, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ665 : Fin 3 → Fin 1
s₃₆ₗ665 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 666: 路径 (9, 8, 6, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ666 : Fin 3 → Fin 1
s₃₆ₗ666 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 667: 路径 (9, 8, 6, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ667 : Fin 2 → Fin 1
s₃₆ₗ667 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 668: 路径 (9, 8, 6, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ668 : Fin 1 → Fin 3 → Trit
A₃₆ₗ668 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ668 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ668 c k) ⊗ (ω₃₆ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ668 fzero fzero = refl
orth₃₆ₗ668 fzero (fsuc fzero) = refl
orth₃₆ₗ668 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ668 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ668 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ668 = line-bound≡ B₃₆ A₃₆ₗ668 9 refl

--   叶 669: 路径 (9, 8, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ669 : Fin 3 → Fin 1
s₃₆ₗ669 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 670: 路径 (9, 8, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ670 : Fin 3 → Fin 1
s₃₆ₗ670 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 671: 路径 (9, 8, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ671 : Fin 3 → Fin 1
s₃₆ₗ671 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 672: 路径 (9, 8, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ672 : Fin 3 → Fin 1
s₃₆ₗ672 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 673: 路径 (9, 8, 6, 4, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ673 : Fin 1 → Fin 3 → Trit
A₃₆ₗ673 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ673 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ673 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ673 fzero fzero = refl
orth₃₆ₗ673 fzero (fsuc fzero) = refl
orth₃₆ₗ673 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ673 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ673 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ673 = line-bound≡ B₃₆ A₃₆ₗ673 9 refl

--   叶 674: 路径 (9, 8, 6, 4, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ674 : Fin 1 → Fin 3 → Trit
A₃₆ₗ674 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ674 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ674 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ674 fzero fzero = refl
orth₃₆ₗ674 fzero (fsuc fzero) = refl
orth₃₆ₗ674 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ674 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ674 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ674 = line-bound≡ B₃₆ A₃₆ₗ674 9 refl

--   叶 675: 路径 (9, 8, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ675 : Fin 2 → Fin 1
s₃₆ₗ675 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 676: 路径 (9, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ676 : Fin 3 → Fin 1
s₃₆ₗ676 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 677: 路径 (9, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ677 : Fin 3 → Fin 1
s₃₆ₗ677 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 678: 路径 (9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ678 : Fin 3 → Fin 1
s₃₆ₗ678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 679: 路径 (9, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ679 : Fin 3 → Fin 1
s₃₆ₗ679 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 680: 路径 (9, 8, 6, 5, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ680 : Fin 1 → Fin 3 → Trit
A₃₆ₗ680 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ680 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ680 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ680 fzero fzero = refl
orth₃₆ₗ680 fzero (fsuc fzero) = refl
orth₃₆ₗ680 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ680 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ680 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ680 = line-bound≡ B₃₆ A₃₆ₗ680 9 refl

--   叶 681: 路径 (9, 8, 6, 5, 3), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ681 : Fin 1 → Fin 3 → Trit
A₃₆ₗ681 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ681 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ681 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ681 fzero fzero = refl
orth₃₆ₗ681 fzero (fsuc fzero) = refl
orth₃₆ₗ681 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ681 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ681 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ681 = line-bound≡ B₃₆ A₃₆ₗ681 9 refl

--   叶 682: 路径 (9, 8, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ682 : Fin 3 → Fin 1
s₃₆ₗ682 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 683: 路径 (9, 8, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ683 : Fin 3 → Fin 1
s₃₆ₗ683 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 684: 路径 (9, 8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ684 : Fin 3 → Fin 1
s₃₆ₗ684 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 685: 路径 (9, 8, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ685 : Fin 3 → Fin 1
s₃₆ₗ685 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 686: 路径 (9, 8, 6, 5, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ686 : Fin 1 → Fin 3 → Trit
A₃₆ₗ686 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ686 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ686 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ686 fzero fzero = refl
orth₃₆ₗ686 fzero (fsuc fzero) = refl
orth₃₆ₗ686 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ686 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ686 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ686 = line-bound≡ B₃₆ A₃₆ₗ686 9 refl

--   叶 687: 路径 (9, 8, 6, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ687 : Fin 1 → Fin 3 → Trit
A₃₆ₗ687 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ687 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ687 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ687 fzero fzero = refl
orth₃₆ₗ687 fzero (fsuc fzero) = refl
orth₃₆ₗ687 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ687 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ687 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ687 = line-bound≡ B₃₆ A₃₆ₗ687 9 refl

--   叶 688: 路径 (9, 8, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ688 : Fin 2 → Fin 1
s₃₆ₗ688 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 689: 路径 (9, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ689 : Fin 2 → Fin 1
s₃₆ₗ689 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 690: 路径 (9, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ690 : Fin 2 → Fin 1
s₃₆ₗ690 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 691: 路径 (9, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ691 : Fin 3 → Fin 1
s₃₆ₗ691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 692: 路径 (9, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ692 : Fin 3 → Fin 1
s₃₆ₗ692 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 693: 路径 (9, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ693 : Fin 3 → Fin 1
s₃₆ₗ693 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 694: 路径 (9, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ694 : Fin 3 → Fin 1
s₃₆ₗ694 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 695: 路径 (9, 8, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ695 : Fin 3 → Fin 1
s₃₆ₗ695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 696: 路径 (9, 8, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ696 : Fin 3 → Fin 1
s₃₆ₗ696 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 697: 路径 (9, 8, 7, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ697 : Fin 3 → Fin 1
s₃₆ₗ697 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 698: 路径 (9, 8, 7, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ698 : Fin 3 → Fin 1
s₃₆ₗ698 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 699: 路径 (9, 8, 7, 2, 2), 选格 [3, 4], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ699 : Fin 2 → Fin 1
s₃₆ₗ699 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 700: 路径 (9, 8, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ700 : Fin 3 → Fin 1
s₃₆ₗ700 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 701: 路径 (9, 8, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ701 : Fin 3 → Fin 1
s₃₆ₗ701 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 702: 路径 (9, 8, 7, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ702 : Fin 3 → Fin 1
s₃₆ₗ702 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 703: 路径 (9, 8, 7, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ703 : Fin 3 → Fin 1
s₃₆ₗ703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 704: 路径 (9, 8, 7, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ704 : Fin 3 → Fin 1
s₃₆ₗ704 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 705: 路径 (9, 8, 7, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ705 : Fin 3 → Fin 1
s₃₆ₗ705 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 706: 路径 (9, 8, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ706 : Fin 3 → Fin 1
s₃₆ₗ706 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 707: 路径 (9, 8, 7, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ707 : Fin 3 → Fin 1
s₃₆ₗ707 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 708: 路径 (9, 8, 7, 3, 2, 2), 选格 [4, 5], 平面, 块 2; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ708 : Fin 2 → Fin 1
s₃₆ₗ708 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 709: 路径 (9, 8, 7, 3, 3), 选格 [3, 4], 平面, 块 3; 证书: 轨道 11（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ709 : Fin 2 → Fin 1
s₃₆ₗ709 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 710: 路径 (9, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ710 : Fin 3 → Fin 1
s₃₆ₗ710 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 711: 路径 (9, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ711 : Fin 3 → Fin 1
s₃₆ₗ711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 712: 路径 (9, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ712 : Fin 3 → Fin 1
s₃₆ₗ712 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 713: 路径 (9, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ713 : Fin 3 → Fin 1
s₃₆ₗ713 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 714: 路径 (9, 8, 7, 4, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ714 : Fin 1 → Fin 3 → Trit
A₃₆ₗ714 fzero = vec₃ T₂ T₁ T₀
orth₃₆ₗ714 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ714 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ714 fzero fzero = refl
orth₃₆ₗ714 fzero (fsuc fzero) = refl
orth₃₆ₗ714 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ714 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ714 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ714 = line-bound≡ B₃₆ A₃₆ₗ714 9 refl

--   叶 715: 路径 (9, 8, 7, 4, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ715 : Fin 1 → Fin 3 → Trit
A₃₆ₗ715 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ715 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ715 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ715 fzero fzero = refl
orth₃₆ₗ715 fzero (fsuc fzero) = refl
orth₃₆ₗ715 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ715 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ715 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ715 = line-bound≡ B₃₆ A₃₆ₗ715 9 refl

--   叶 716: 路径 (9, 8, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ716 : Fin 2 → Fin 1
s₃₆ₗ716 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 717: 路径 (9, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ717 : Fin 3 → Fin 1
s₃₆ₗ717 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 718: 路径 (9, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ718 : Fin 3 → Fin 1
s₃₆ₗ718 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 719: 路径 (9, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ719 : Fin 3 → Fin 1
s₃₆ₗ719 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 720: 路径 (9, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ720 : Fin 3 → Fin 1
s₃₆ₗ720 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 721: 路径 (9, 8, 7, 5, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ721 : Fin 1 → Fin 3 → Trit
A₃₆ₗ721 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ721 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ721 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ721 fzero fzero = refl
orth₃₆ₗ721 fzero (fsuc fzero) = refl
orth₃₆ₗ721 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ721 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ721 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ721 = line-bound≡ B₃₆ A₃₆ₗ721 9 refl

--   叶 722: 路径 (9, 8, 7, 5, 3), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ722 : Fin 1 → Fin 3 → Trit
A₃₆ₗ722 fzero = vec₃ T₁ T₁ T₁
orth₃₆ₗ722 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ722 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ722 fzero fzero = refl
orth₃₆ₗ722 fzero (fsuc fzero) = refl
orth₃₆ₗ722 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ722 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ722 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ722 = line-bound≡ B₃₆ A₃₆ₗ722 9 refl

--   叶 723: 路径 (9, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ723 : Fin 3 → Fin 1
s₃₆ₗ723 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 724: 路径 (9, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ724 : Fin 3 → Fin 1
s₃₆ₗ724 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 725: 路径 (9, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ725 : Fin 3 → Fin 1
s₃₆ₗ725 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 726: 路径 (9, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ726 : Fin 3 → Fin 1
s₃₆ₗ726 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 727: 路径 (9, 8, 7, 5, 4, 2), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ727 : Fin 1 → Fin 3 → Trit
A₃₆ₗ727 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ727 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ727 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ727 fzero fzero = refl
orth₃₆ₗ727 fzero (fsuc fzero) = refl
orth₃₆ₗ727 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ727 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ727 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ727 = line-bound≡ B₃₆ A₃₆ₗ727 9 refl

--   叶 728: 路径 (9, 8, 7, 5, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ728 : Fin 1 → Fin 3 → Trit
A₃₆ₗ728 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ728 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ728 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ728 fzero fzero = refl
orth₃₆ₗ728 fzero (fsuc fzero) = refl
orth₃₆ₗ728 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ728 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ728 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ728 = line-bound≡ B₃₆ A₃₆ₗ728 9 refl

--   叶 729: 路径 (9, 8, 7, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ729 : Fin 2 → Fin 1
s₃₆ₗ729 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 730: 路径 (9, 8, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ730 : Fin 2 → Fin 1
s₃₆ₗ730 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 731: 路径 (9, 8, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ731 : Fin 3 → Fin 1
s₃₆ₗ731 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 732: 路径 (9, 8, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ732 : Fin 3 → Fin 1
s₃₆ₗ732 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 733: 路径 (9, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ733 : Fin 3 → Fin 1
s₃₆ₗ733 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 734: 路径 (9, 8, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ734 : Fin 3 → Fin 1
s₃₆ₗ734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 735: 路径 (9, 8, 7, 6, 2), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ735 : Fin 1 → Fin 3 → Trit
A₃₆ₗ735 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ735 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ735 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ735 fzero fzero = refl
orth₃₆ₗ735 fzero (fsuc fzero) = refl
orth₃₆ₗ735 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ735 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ735 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ735 = line-bound≡ B₃₆ A₃₆ₗ735 9 refl

--   叶 736: 路径 (9, 8, 7, 6, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ736 : Fin 1 → Fin 3 → Trit
A₃₆ₗ736 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ736 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ736 c k) ⊗ (ω₃₆ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ736 fzero fzero = refl
orth₃₆ₗ736 fzero (fsuc fzero) = refl
orth₃₆ₗ736 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ736 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ736 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ736 = line-bound≡ B₃₆ A₃₆ₗ736 9 refl

--   叶 737: 路径 (9, 8, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ737 : Fin 3 → Fin 1
s₃₆ₗ737 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 738: 路径 (9, 8, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ738 : Fin 3 → Fin 1
s₃₆ₗ738 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 739: 路径 (9, 8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ739 : Fin 3 → Fin 1
s₃₆ₗ739 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 740: 路径 (9, 8, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ740 : Fin 3 → Fin 1
s₃₆ₗ740 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 741: 路径 (9, 8, 7, 6, 4, 2), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ741 : Fin 1 → Fin 3 → Trit
A₃₆ₗ741 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ741 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ741 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ741 fzero fzero = refl
orth₃₆ₗ741 fzero (fsuc fzero) = refl
orth₃₆ₗ741 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ741 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ741 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ741 = line-bound≡ B₃₆ A₃₆ₗ741 9 refl

--   叶 742: 路径 (9, 8, 7, 6, 4, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ742 : Fin 1 → Fin 3 → Trit
A₃₆ₗ742 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ742 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ742 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ742 fzero fzero = refl
orth₃₆ₗ742 fzero (fsuc fzero) = refl
orth₃₆ₗ742 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ742 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ742 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ742 = line-bound≡ B₃₆ A₃₆ₗ742 9 refl

--   叶 743: 路径 (9, 8, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ743 : Fin 2 → Fin 1
s₃₆ₗ743 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 744: 路径 (9, 8, 7, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ744 : Fin 3 → Fin 1
s₃₆ₗ744 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 745: 路径 (9, 8, 7, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ745 : Fin 3 → Fin 1
s₃₆ₗ745 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 746: 路径 (9, 8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ746 : Fin 3 → Fin 1
s₃₆ₗ746 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 747: 路径 (9, 8, 7, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ747 : Fin 3 → Fin 1
s₃₆ₗ747 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 748: 路径 (9, 8, 7, 6, 5, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ748 : Fin 1 → Fin 3 → Trit
A₃₆ₗ748 fzero = vec₃ T₁ T₂ T₁
orth₃₆ₗ748 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ748 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ748 fzero fzero = refl
orth₃₆ₗ748 fzero (fsuc fzero) = refl
orth₃₆ₗ748 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ748 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ748 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ748 = line-bound≡ B₃₆ A₃₆ₗ748 9 refl

--   叶 749: 路径 (9, 8, 7, 6, 5, 3), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ749 : Fin 1 → Fin 3 → Trit
A₃₆ₗ749 fzero = vec₃ T₂ T₂ T₁
orth₃₆ₗ749 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ749 c k) ⊗ (ω₃₆ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₆ₗ749 fzero fzero = refl
orth₃₆ₗ749 fzero (fsuc fzero) = refl
orth₃₆ₗ749 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ749 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ749 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ749 = line-bound≡ B₃₆ A₃₆ₗ749 9 refl

--   叶 750: 路径 (9, 8, 7, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ750 : Fin 3 → Fin 1
s₃₆ₗ750 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 751: 路径 (9, 8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ751 : Fin 3 → Fin 1
s₃₆ₗ751 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 752: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ752 : Fin 3 → Fin 1
s₃₆ₗ752 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 753: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₆ₗ753 : Fin 3 → Fin 1
s₃₆ₗ753 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 754: 路径 (9, 8, 7, 6, 5, 4, 2), 选格 [2, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ754 : Fin 1 → Fin 3 → Trit
A₃₆ₗ754 fzero = vec₃ T₂ T₁ T₁
orth₃₆ₗ754 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ754 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₆ₗ754 fzero fzero = refl
orth₃₆ₗ754 fzero (fsuc fzero) = refl
orth₃₆ₗ754 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ754 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ754 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ754 = line-bound≡ B₃₆ A₃₆ₗ754 9 refl

--   叶 755: 路径 (9, 8, 7, 6, 5, 4, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₆ₗ755 : Fin 1 → Fin 3 → Trit
A₃₆ₗ755 fzero = vec₃ T₁ T₁ T₀
orth₃₆ₗ755 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₆ₗ755 c k) ⊗ (ω₃₆ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₆ₗ755 fzero fzero = refl
orth₃₆ₗ755 fzero (fsuc fzero) = refl
orth₃₆ₗ755 fzero (fsuc (fsuc fzero)) = refl
hyp₃₆ₗ755 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₆ₗ755 c k) ⊗ (T₃₆ k y z))) r → 9 ≤ r
hyp₃₆ₗ755 = line-bound≡ B₃₆ A₃₆ₗ755 9 refl

--   叶 756: 路径 (9, 8, 7, 6, 5, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ756 : Fin 2 → Fin 1
s₃₆ₗ756 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 757: 路径 (9, 8, 7, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ757 : Fin 2 → Fin 1
s₃₆ₗ757 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 758: 路径 (9, 8, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ758 : Fin 2 → Fin 1
s₃₆ₗ758 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 759: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ759 : Fin 2 → Fin 1
s₃₆ₗ759 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 760: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ760 : Fin 2 → Fin 1
s₃₆ₗ760 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 761: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₆ₗ761 : Fin 2 → Fin 1
s₃₆ₗ761 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₆k₀t₉ : BT 13 12 3 ω₃₆ (Pos 3) (Out 3) T₃₆ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
sub₃₆k₀t₉ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₆ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ761 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ760 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ759 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ758 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ757 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ756 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₃₆ₗ755 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ755 9 hyp₃₆ₗ755 ≤-refl
                    , leaf 1 3 A₃₆ₗ754 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ754 9 hyp₃₆ₗ754 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ753 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ752 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ751 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ750 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₆ₗ749 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ749 9 hyp₃₆ₗ749 ≤-refl
                 , leaf 1 3 A₃₆ₗ748 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ748 9 hyp₃₆ₗ748 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ747 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ746 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ745 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ744 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ743 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ742 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ742 9 hyp₃₆ₗ742 ≤-refl
                 , leaf 1 3 A₃₆ₗ741 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ741 9 hyp₃₆ₗ741 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ740 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ739 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ738 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ737 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ736 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ736 9 hyp₃₆ₗ736 ≤-refl
              , leaf 1 3 A₃₆ₗ735 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ735 9 hyp₃₆ₗ735 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ733 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ732 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ731 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ730 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ729 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ728 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ728 9 hyp₃₆ₗ728 ≤-refl
                 , leaf 1 3 A₃₆ₗ727 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ727 9 hyp₃₆ₗ727 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ726 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ725 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ724 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ723 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ722 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ722 9 hyp₃₆ₗ722 ≤-refl
              , leaf 1 3 A₃₆ₗ721 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ721 9 hyp₃₆ₗ721 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ720 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ719 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ718 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ717 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ716 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ715 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ715 9 hyp₃₆ₗ715 ≤-refl
              , leaf 1 3 A₃₆ₗ714 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ714 9 hyp₃₆ₗ714 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ713 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ712 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ710 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ709 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ708 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ707 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ706 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ705 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ704 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ702 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ701 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ700 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ699 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ698 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ697 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ696 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ694 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ693 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ692 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ690 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ689 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ688 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ687 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ687 9 hyp₃₆ₗ687 ≤-refl
                 , leaf 1 3 A₃₆ₗ686 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ686 9 hyp₃₆ₗ686 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ685 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ684 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ683 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ682 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ681 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ681 9 hyp₃₆ₗ681 ≤-refl
              , leaf 1 3 A₃₆ₗ680 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ680 9 hyp₃₆ₗ680 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ679 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ677 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ676 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ675 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ674 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ674 9 hyp₃₆ₗ674 ≤-refl
              , leaf 1 3 A₃₆ₗ673 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ673 9 hyp₃₆ₗ673 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ672 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ671 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ670 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ669 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ668 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ668 9 hyp₃₆ₗ668 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ667 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ666 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ665 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ664 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ663 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ662 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ660 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ658 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ657 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ656 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ656 9 hyp₃₆ₗ656 ≤-refl
              , leaf 1 3 A₃₆ₗ655 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ655 9 hyp₃₆ₗ655 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ652 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ650 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ649 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ649 9 hyp₃₆ₗ649 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ647 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ645 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ644 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ644 9 hyp₃₆ₗ644 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ643 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ642 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ641 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ640 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ639 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ638 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ638 9 hyp₃₆ₗ638 ≤-refl
           , leaf 1 3 A₃₆ₗ637 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ637 9 hyp₃₆ₗ637 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ636 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ635 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ632 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ631 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ630 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ629 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ628 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ627 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ626 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ624 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ622 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ621 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ617 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ614 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ613 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ612 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ611 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ610 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₃₆ₗ609 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ609 9 hyp₃₆ₗ609 ≤-refl
                 , leaf 1 3 A₃₆ₗ608 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ608 9 hyp₃₆ₗ608 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ607 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ605 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ604 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₆ₗ603 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ603 9 hyp₃₆ₗ603 ≤-refl
              , leaf 1 3 A₃₆ₗ602 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ602 9 hyp₃₆ₗ602 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ599 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ598 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ597 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ596 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ596 9 hyp₃₆ₗ596 ≤-refl
              , leaf 1 3 A₃₆ₗ595 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ595 9 hyp₃₆ₗ595 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ591 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ590 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ589 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ589 9 hyp₃₆ₗ589 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ585 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ584 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ584 9 hyp₃₆ₗ584 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ582 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ578 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ577 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ577 9 hyp₃₆ₗ577 ≤-refl
              , leaf 1 3 A₃₆ₗ576 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ576 9 hyp₃₆ₗ576 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ575 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ573 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ572 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ571 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ571 9 hyp₃₆ₗ571 ≤-refl
           , leaf 1 3 A₃₆ₗ570 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ570 9 hyp₃₆ₗ570 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ568 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ564 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ564 9 hyp₃₆ₗ564 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ563 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ561 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ553 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ552 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ551 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ540 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ539 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ535 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ534 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ532 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ532 9 hyp₃₆ₗ532 ≤-refl
              , leaf 1 3 A₃₆ₗ531 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ531 9 hyp₃₆ₗ531 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ528 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ526 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₃₆ₗ525 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ525 9 hyp₃₆ₗ525 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₆ₗ520 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ520 9 hyp₃₆ₗ520 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ519 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ514 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ514 9 hyp₃₆ₗ514 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ513 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ512 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ507 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ501 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ498 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ495 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ494 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ492 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ485 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ483 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ483 9 hyp₃₆ₗ483 ≤-refl
           , leaf 1 3 A₃₆ₗ482 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ482 9 hyp₃₆ₗ482 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ478 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ477 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₃₆ₗ476 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ476 9 hyp₃₆ₗ476 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ475 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ472 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₆ₗ471 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ471 9 hyp₃₆ₗ471 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ470 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , leaf 1 3 A₃₆ₗ465 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₆ₗ465 9 hyp₃₆ₗ465 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ464 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ462 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ457 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ3 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ455 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ453 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₆ₚ2 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₆ₗ445 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ444 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ443 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₆ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₆ₗ437 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

