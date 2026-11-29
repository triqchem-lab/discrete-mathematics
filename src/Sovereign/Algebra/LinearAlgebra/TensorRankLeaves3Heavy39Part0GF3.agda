{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39Part0GF3
-- M55 重条目分册 39 的树的第 0 部分（791 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy39DataGF3; 主模块 TensorRankLeaves3Heavy39GF3 把各部分接回去并给出 V₃₉-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy39Part0GF3 where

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
-- 树的第 0 部分: 791 片叶子, 11 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (0), 1 片叶子
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ0 : Fin 3 → Fin 1
s₃₉ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₉k₀t₀ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ fzero) (suc zero)
sub₃₉k₀t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
       )
    )

-- 子树 1: 路径 (1), 3 片叶子
--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ1 : Fin 3 → Fin 1
s₃₉ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ2 : Fin 3 → Fin 1
s₃₉ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (1, 1, 1), 选格 [0, 1, 2], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ3 : Fin 3 → Fin 1
s₃₉ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₉k₀t₁ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc fzero)) (suc (suc zero))
sub₃₉k₀t₁ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 2: 路径 (2), 9 片叶子
--   叶 4: 路径 (2, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ4 : Fin 3 → Fin 1
s₃₉ₗ4 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 5: 路径 (2, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ5 : Fin 3 → Fin 1
s₃₉ₗ5 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 6: 路径 (2, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ6 : Fin 3 → Fin 1
s₃₉ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 7: 路径 (2, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ7 : Fin 3 → Fin 1
s₃₉ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (2, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ8 : Fin 3 → Fin 1
s₃₉ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 9: 路径 (2, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ9 : Fin 3 → Fin 1
s₃₉ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 10: 路径 (2, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ10 : Fin 3 → Fin 1
s₃₉ₗ10 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 11: 路径 (2, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ11 : Fin 3 → Fin 1
s₃₉ₗ11 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 12: 路径 (2, 2, 2), 选格 [0, 1, 2], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ12 : Fin 3 → Fin 1
s₃₉ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₉k₀t₂ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc fzero))) (suc (suc (suc zero)))
sub₃₉k₀t₂ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ11 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ10 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ5 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ4 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 3: 路径 (3), 27 片叶子
--   叶 13: 路径 (3, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ13 : Fin 3 → Fin 1
s₃₉ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 14: 路径 (3, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ14 : Fin 3 → Fin 1
s₃₉ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (3, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ15 : Fin 3 → Fin 1
s₃₉ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 16: 路径 (3, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ16 : Fin 3 → Fin 1
s₃₉ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 17: 路径 (3, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ17 : Fin 3 → Fin 1
s₃₉ₗ17 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 18: 路径 (3, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ18 : Fin 3 → Fin 1
s₃₉ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 19: 路径 (3, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ19 : Fin 3 → Fin 1
s₃₉ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (3, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ20 : Fin 3 → Fin 1
s₃₉ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 21: 路径 (3, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ21 : Fin 3 → Fin 1
s₃₉ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 22: 路径 (3, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ22 : Fin 3 → Fin 1
s₃₉ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 23: 路径 (3, 2, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ23 : Fin 3 → Fin 1
s₃₉ₗ23 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 24: 路径 (3, 2, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ24 : Fin 3 → Fin 1
s₃₉ₗ24 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 25: 路径 (3, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ25 : Fin 3 → Fin 1
s₃₉ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 26: 路径 (3, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ26 : Fin 3 → Fin 1
s₃₉ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 27: 路径 (3, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ27 : Fin 3 → Fin 1
s₃₉ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 28: 路径 (3, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ28 : Fin 3 → Fin 1
s₃₉ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 29: 路径 (3, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ29 : Fin 3 → Fin 1
s₃₉ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 30: 路径 (3, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ30 : Fin 3 → Fin 1
s₃₉ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (3, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ31 : Fin 3 → Fin 1
s₃₉ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 32: 路径 (3, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ32 : Fin 3 → Fin 1
s₃₉ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (3, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ33 : Fin 3 → Fin 1
s₃₉ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 34: 路径 (3, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ34 : Fin 3 → Fin 1
s₃₉ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 35: 路径 (3, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ35 : Fin 3 → Fin 1
s₃₉ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 36: 路径 (3, 3, 2, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ36 : Fin 3 → Fin 1
s₃₉ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 37: 路径 (3, 3, 2, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ37 : Fin 3 → Fin 1
s₃₉ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 38: 路径 (3, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ38 : Fin 3 → Fin 1
s₃₉ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 39: 路径 (3, 3, 3), 选格 [0, 1, 2], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ39 : Fin 3 → Fin 1
s₃₉ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₉k₀t₃ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc fzero)))) (suc (suc (suc (suc zero))))
sub₃₉k₀t₃ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ24 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ23 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ17 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 4: 路径 (4), 81 片叶子
--   叶 40: 路径 (4, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ40 : Fin 3 → Fin 1
s₃₉ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 41: 路径 (4, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ41 : Fin 3 → Fin 1
s₃₉ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 42: 路径 (4, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ42 : Fin 3 → Fin 1
s₃₉ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (4, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ43 : Fin 3 → Fin 1
s₃₉ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 44: 路径 (4, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ44 : Fin 3 → Fin 1
s₃₉ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 45: 路径 (4, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ45 : Fin 3 → Fin 1
s₃₉ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 46: 路径 (4, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ46 : Fin 3 → Fin 1
s₃₉ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 47: 路径 (4, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ47 : Fin 3 → Fin 1
s₃₉ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 48: 路径 (4, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ48 : Fin 3 → Fin 1
s₃₉ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 49: 路径 (4, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ49 : Fin 3 → Fin 1
s₃₉ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 50: 路径 (4, 2, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ50 : Fin 3 → Fin 1
s₃₉ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 51: 路径 (4, 2, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ51 : Fin 3 → Fin 1
s₃₉ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 52: 路径 (4, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ52 : Fin 3 → Fin 1
s₃₉ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 53: 路径 (4, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ53 : Fin 3 → Fin 1
s₃₉ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 54: 路径 (4, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ54 : Fin 3 → Fin 1
s₃₉ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 55: 路径 (4, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ55 : Fin 3 → Fin 1
s₃₉ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 56: 路径 (4, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ56 : Fin 3 → Fin 1
s₃₉ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 57: 路径 (4, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ57 : Fin 3 → Fin 1
s₃₉ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 58: 路径 (4, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ58 : Fin 3 → Fin 1
s₃₉ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 59: 路径 (4, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ59 : Fin 3 → Fin 1
s₃₉ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 60: 路径 (4, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ60 : Fin 3 → Fin 1
s₃₉ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 61: 路径 (4, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ61 : Fin 3 → Fin 1
s₃₉ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 62: 路径 (4, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ62 : Fin 3 → Fin 1
s₃₉ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 63: 路径 (4, 3, 2, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ63 : Fin 3 → Fin 1
s₃₉ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 64: 路径 (4, 3, 2, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ64 : Fin 3 → Fin 1
s₃₉ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 65: 路径 (4, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ65 : Fin 3 → Fin 1
s₃₉ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 66: 路径 (4, 3, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ66 : Fin 3 → Fin 1
s₃₉ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 67: 路径 (4, 3, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ67 : Fin 3 → Fin 1
s₃₉ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 68: 路径 (4, 3, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ68 : Fin 3 → Fin 1
s₃₉ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 69: 路径 (4, 3, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ69 : Fin 3 → Fin 1
s₃₉ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 70: 路径 (4, 3, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ70 : Fin 3 → Fin 1
s₃₉ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (4, 3, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ71 : Fin 3 → Fin 1
s₃₉ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 72: 路径 (4, 3, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ72 : Fin 3 → Fin 1
s₃₉ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 73: 路径 (4, 3, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ73 : Fin 3 → Fin 1
s₃₉ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 74: 路径 (4, 3, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ74 : Fin 3 → Fin 1
s₃₉ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 75: 路径 (4, 3, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ75 : Fin 3 → Fin 1
s₃₉ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 76: 路径 (4, 3, 3, 2, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ76 : Fin 3 → Fin 1
s₃₉ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 77: 路径 (4, 3, 3, 2, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ77 : Fin 3 → Fin 1
s₃₉ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 78: 路径 (4, 3, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ78 : Fin 3 → Fin 1
s₃₉ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 79: 路径 (4, 3, 3, 3), 选格 [1, 2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ79 : Fin 3 → Fin 1
s₃₉ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (4, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ80 : Fin 3 → Fin 1
s₃₉ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 81: 路径 (4, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ81 : Fin 3 → Fin 1
s₃₉ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 82: 路径 (4, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ82 : Fin 3 → Fin 1
s₃₉ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 83: 路径 (4, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ83 : Fin 3 → Fin 1
s₃₉ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 84: 路径 (4, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ84 : Fin 3 → Fin 1
s₃₉ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 85: 路径 (4, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ85 : Fin 3 → Fin 1
s₃₉ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 86: 路径 (4, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ86 : Fin 3 → Fin 1
s₃₉ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 87: 路径 (4, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ87 : Fin 3 → Fin 1
s₃₉ₗ87 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 88: 路径 (4, 4, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ88 : Fin 3 → Fin 1
s₃₉ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (4, 4, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ89 : Fin 3 → Fin 1
s₃₉ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (4, 4, 2, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ90 : Fin 3 → Fin 1
s₃₉ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 91: 路径 (4, 4, 2, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ91 : Fin 3 → Fin 1
s₃₉ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 92: 路径 (4, 4, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ92 : Fin 3 → Fin 1
s₃₉ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 93: 路径 (4, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ93 : Fin 3 → Fin 1
s₃₉ₗ93 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 94: 路径 (4, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ94 : Fin 3 → Fin 1
s₃₉ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 95: 路径 (4, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ95 : Fin 3 → Fin 1
s₃₉ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (4, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ96 : Fin 3 → Fin 1
s₃₉ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 97: 路径 (4, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ97 : Fin 3 → Fin 1
s₃₉ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 98: 路径 (4, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ98 : Fin 3 → Fin 1
s₃₉ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 99: 路径 (4, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ99 : Fin 3 → Fin 1
s₃₉ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 100: 路径 (4, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ100 : Fin 3 → Fin 1
s₃₉ₗ100 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 101: 路径 (4, 4, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ101 : Fin 3 → Fin 1
s₃₉ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 102: 路径 (4, 4, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ102 : Fin 3 → Fin 1
s₃₉ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (4, 4, 3, 2, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ103 : Fin 3 → Fin 1
s₃₉ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 104: 路径 (4, 4, 3, 2, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ104 : Fin 3 → Fin 1
s₃₉ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (4, 4, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ105 : Fin 3 → Fin 1
s₃₉ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (4, 4, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ106 : Fin 3 → Fin 1
s₃₉ₗ106 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 107: 路径 (4, 4, 3, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ107 : Fin 3 → Fin 1
s₃₉ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 108: 路径 (4, 4, 3, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ108 : Fin 3 → Fin 1
s₃₉ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 109: 路径 (4, 4, 3, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ109 : Fin 3 → Fin 1
s₃₉ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 110: 路径 (4, 4, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ110 : Fin 3 → Fin 1
s₃₉ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 111: 路径 (4, 4, 3, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ111 : Fin 3 → Fin 1
s₃₉ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 112: 路径 (4, 4, 3, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ112 : Fin 3 → Fin 1
s₃₉ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 113: 路径 (4, 4, 3, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ113 : Fin 3 → Fin 1
s₃₉ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 114: 路径 (4, 4, 3, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ114 : Fin 3 → Fin 1
s₃₉ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (4, 4, 3, 3, 2, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ115 : Fin 3 → Fin 1
s₃₉ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 116: 路径 (4, 4, 3, 3, 2, 2, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ116 : Fin 3 → Fin 1
s₃₉ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 117: 路径 (4, 4, 3, 3, 2, 2, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ117 : Fin 3 → Fin 1
s₃₉ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 118: 路径 (4, 4, 3, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ118 : Fin 3 → Fin 1
s₃₉ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 119: 路径 (4, 4, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ119 : Fin 3 → Fin 1
s₃₉ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (4, 4, 4), 选格 [0, 1, 2], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ120 : Fin 3 → Fin 1
s₃₉ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₃₉k₀t₄ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (suc (suc (suc (suc (suc zero)))))
sub₃₉k₀t₄ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ106 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ100 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ93 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ87 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 5: 路径 (5), 1 片叶子
--   叶 121: 路径 (5), 选格 [0], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ121 : Fin 1 → Fin 1
s₃₉ₗ121 = (λ { fzero → fzero })

sub₃₉k₀t₅ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (suc (suc (suc (suc (suc (suc zero))))))
sub₃₉k₀t₅ = (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ121 (λ { fzero → refl }) ≤-refl)

-- 子树 6: 路径 (6), 1 片叶子
--   叶 122: 路径 (6), 选格 [0], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ122 : Fin 1 → Fin 1
s₃₉ₗ122 = (λ { fzero → fzero })

sub₃₉k₀t₆ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (suc (suc (suc (suc (suc (suc (suc zero)))))))
sub₃₉k₀t₆ = (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ122 (λ { fzero → refl }) ≤-refl)

-- 子树 7: 路径 (7), 61 片叶子
--   叶 123: 路径 (7, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ123 : Fin 3 → Fin 1
s₃₉ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 124: 路径 (7, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ124 : Fin 3 → Fin 1
s₃₉ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 125: 路径 (7, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ125 : Fin 3 → Fin 1
s₃₉ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 126: 路径 (7, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ126 : Fin 3 → Fin 1
s₃₉ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 127: 路径 (7, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ127 : Fin 3 → Fin 1
s₃₉ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 128: 路径 (7, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ128 : Fin 3 → Fin 1
s₃₉ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 129: 路径 (7, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ129 : Fin 3 → Fin 1
s₃₉ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 130: 路径 (7, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ130 : Fin 3 → Fin 1
s₃₉ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 131: 路径 (7, 2, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ131 : Fin 1 → Fin 3 → Trit
A₃₉ₗ131 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ131 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ131 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ131 fzero fzero = refl
orth₃₉ₗ131 fzero (fsuc fzero) = refl
orth₃₉ₗ131 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ131 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ131 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ131 = line-bound≡ B₃₉ A₃₉ₗ131 9 refl

--   叶 132: 路径 (7, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ132 : Fin 3 → Fin 1
s₃₉ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 133: 路径 (7, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ133 : Fin 3 → Fin 1
s₃₉ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 134: 路径 (7, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ134 : Fin 3 → Fin 1
s₃₉ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 135: 路径 (7, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ135 : Fin 3 → Fin 1
s₃₉ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 136: 路径 (7, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ136 : Fin 3 → Fin 1
s₃₉ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 137: 路径 (7, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ137 : Fin 3 → Fin 1
s₃₉ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 138: 路径 (7, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ138 : Fin 3 → Fin 1
s₃₉ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 139: 路径 (7, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ139 : Fin 3 → Fin 1
s₃₉ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 140: 路径 (7, 3, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ140 : Fin 1 → Fin 3 → Trit
A₃₉ₗ140 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ140 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ140 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ140 fzero fzero = refl
orth₃₉ₗ140 fzero (fsuc fzero) = refl
orth₃₉ₗ140 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ140 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ140 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ140 = line-bound≡ B₃₉ A₃₉ₗ140 9 refl

--   叶 141: 路径 (7, 3, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ141 : Fin 1 → Fin 3 → Trit
A₃₉ₗ141 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ141 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ141 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ141 fzero fzero = refl
orth₃₉ₗ141 fzero (fsuc fzero) = refl
orth₃₉ₗ141 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ141 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ141 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ141 = line-bound≡ B₃₉ A₃₉ₗ141 9 refl

--   叶 142: 路径 (7, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ142 : Fin 3 → Fin 1
s₃₉ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 143: 路径 (7, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ143 : Fin 3 → Fin 1
s₃₉ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 144: 路径 (7, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ144 : Fin 3 → Fin 1
s₃₉ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (7, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ145 : Fin 3 → Fin 1
s₃₉ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 146: 路径 (7, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ146 : Fin 3 → Fin 1
s₃₉ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 147: 路径 (7, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ147 : Fin 3 → Fin 1
s₃₉ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (7, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ148 : Fin 3 → Fin 1
s₃₉ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 149: 路径 (7, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ149 : Fin 3 → Fin 1
s₃₉ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 150: 路径 (7, 4, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ150 : Fin 1 → Fin 3 → Trit
A₃₉ₗ150 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ150 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ150 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ150 fzero fzero = refl
orth₃₉ₗ150 fzero (fsuc fzero) = refl
orth₃₉ₗ150 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ150 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ150 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ150 = line-bound≡ B₃₉ A₃₉ₗ150 9 refl

--   叶 151: 路径 (7, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ151 : Fin 3 → Fin 1
s₃₉ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 152: 路径 (7, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ152 : Fin 3 → Fin 1
s₃₉ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 153: 路径 (7, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ153 : Fin 3 → Fin 1
s₃₉ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 154: 路径 (7, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ154 : Fin 3 → Fin 1
s₃₉ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 155: 路径 (7, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ155 : Fin 3 → Fin 1
s₃₉ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 156: 路径 (7, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ156 : Fin 3 → Fin 1
s₃₉ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 157: 路径 (7, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ157 : Fin 3 → Fin 1
s₃₉ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 158: 路径 (7, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ158 : Fin 3 → Fin 1
s₃₉ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 159: 路径 (7, 4, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ159 : Fin 1 → Fin 3 → Trit
A₃₉ₗ159 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ159 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ159 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ159 fzero fzero = refl
orth₃₉ₗ159 fzero (fsuc fzero) = refl
orth₃₉ₗ159 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ159 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ159 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ159 = line-bound≡ B₃₉ A₃₉ₗ159 9 refl

--   叶 160: 路径 (7, 4, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ160 : Fin 1 → Fin 3 → Trit
A₃₉ₗ160 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ160 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ160 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ160 fzero fzero = refl
orth₃₉ₗ160 fzero (fsuc fzero) = refl
orth₃₉ₗ160 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ160 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ160 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ160 = line-bound≡ B₃₉ A₃₉ₗ160 9 refl

--   叶 161: 路径 (7, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ161 : Fin 3 → Fin 1
s₃₉ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 162: 路径 (7, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ162 : Fin 3 → Fin 1
s₃₉ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 163: 路径 (7, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ163 : Fin 3 → Fin 1
s₃₉ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 164: 路径 (7, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ164 : Fin 3 → Fin 1
s₃₉ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 165: 路径 (7, 4, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ165 : Fin 3 → Fin 1
s₃₉ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 166: 路径 (7, 4, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ166 : Fin 3 → Fin 1
s₃₉ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 167: 路径 (7, 4, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ167 : Fin 3 → Fin 1
s₃₉ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 168: 路径 (7, 4, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ168 : Fin 3 → Fin 1
s₃₉ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 169: 路径 (7, 4, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ169 : Fin 1 → Fin 3 → Trit
A₃₉ₗ169 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ169 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ169 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ169 fzero fzero = refl
orth₃₉ₗ169 fzero (fsuc fzero) = refl
orth₃₉ₗ169 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ169 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ169 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ169 = line-bound≡ B₃₉ A₃₉ₗ169 9 refl

--   叶 170: 路径 (7, 4, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ170 : Fin 3 → Fin 1
s₃₉ₗ170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 171: 路径 (7, 4, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ171 : Fin 3 → Fin 1
s₃₉ₗ171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 172: 路径 (7, 4, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ172 : Fin 3 → Fin 1
s₃₉ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 173: 路径 (7, 4, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ173 : Fin 3 → Fin 1
s₃₉ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 174: 路径 (7, 4, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ174 : Fin 3 → Fin 1
s₃₉ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 175: 路径 (7, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ175 : Fin 3 → Fin 1
s₃₉ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 176: 路径 (7, 4, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ176 : Fin 3 → Fin 1
s₃₉ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 177: 路径 (7, 4, 4, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ177 : Fin 3 → Fin 1
s₃₉ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 178: 路径 (7, 4, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ178 : Fin 1 → Fin 3 → Trit
A₃₉ₗ178 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ178 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ178 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ178 fzero fzero = refl
orth₃₉ₗ178 fzero (fsuc fzero) = refl
orth₃₉ₗ178 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ178 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ178 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ178 = line-bound≡ B₃₉ A₃₉ₗ178 9 refl

--   叶 179: 路径 (7, 4, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ179 : Fin 1 → Fin 3 → Trit
A₃₉ₗ179 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ179 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ179 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ179 fzero fzero = refl
orth₃₉ₗ179 fzero (fsuc fzero) = refl
orth₃₉ₗ179 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ179 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ179 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ179 = line-bound≡ B₃₉ A₃₉ₗ179 9 refl

--   叶 180: 路径 (7, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ180 : Fin 3 → Fin 1
s₃₉ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 181: 路径 (7, 5), 选格 [1], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ181 : Fin 1 → Fin 1
s₃₉ₗ181 = (λ { fzero → fzero })

--   叶 182: 路径 (7, 6), 选格 [1], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ182 : Fin 1 → Fin 1
s₃₉ₗ182 = (λ { fzero → fzero })

--   叶 183: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ183 : Fin 2 → Fin 1
s₃₉ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₉k₀t₇ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
sub₃₉k₀t₇ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ182 (λ { fzero → refl }) ≤-refl)
     , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ181 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ179 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ179 9 hyp₃₉ₗ179 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ178 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ178 9 hyp₃₉ₗ178 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ169 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ169 9 hyp₃₉ₗ169 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ160 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ160 9 hyp₃₉ₗ160 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ159 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ159 9 hyp₃₉ₗ159 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ150 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ150 9 hyp₃₉ₗ150 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ141 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ141 9 hyp₃₉ₗ141 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ140 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ140 9 hyp₃₉ₗ140 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ131 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ131 9 hyp₃₉ₗ131 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 8: 路径 (8), 116 片叶子
--   叶 184: 路径 (8, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ184 : Fin 3 → Fin 1
s₃₉ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 185: 路径 (8, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ185 : Fin 3 → Fin 1
s₃₉ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 186: 路径 (8, 1, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ186 : Fin 1 → Fin 3 → Trit
A₃₉ₗ186 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ186 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ186 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ186 fzero fzero = refl
orth₃₉ₗ186 fzero (fsuc fzero) = refl
orth₃₉ₗ186 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ186 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ186 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ186 = line-bound≡ B₃₉ A₃₉ₗ186 9 refl

--   叶 187: 路径 (8, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ187 : Fin 3 → Fin 1
s₃₉ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (8, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ188 : Fin 3 → Fin 1
s₃₉ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 189: 路径 (8, 2, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ189 : Fin 1 → Fin 3 → Trit
A₃₉ₗ189 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ189 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ189 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ189 fzero fzero = refl
orth₃₉ₗ189 fzero (fsuc fzero) = refl
orth₃₉ₗ189 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ189 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ189 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ189 = line-bound≡ B₃₉ A₃₉ₗ189 9 refl

--   叶 190: 路径 (8, 2, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ190 : Fin 3 → Fin 1
s₃₉ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 191: 路径 (8, 2, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ191 : Fin 3 → Fin 1
s₃₉ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 192: 路径 (8, 2, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ192 : Fin 1 → Fin 3 → Trit
A₃₉ₗ192 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ192 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ192 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ192 fzero fzero = refl
orth₃₉ₗ192 fzero (fsuc fzero) = refl
orth₃₉ₗ192 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ192 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ192 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ192 = line-bound≡ B₃₉ A₃₉ₗ192 9 refl

--   叶 193: 路径 (8, 2, 2, 2), 选格 [1, 2, 3], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ193 : Fin 3 → Fin 1
s₃₉ₗ193 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 194: 路径 (8, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ194 : Fin 3 → Fin 1
s₃₉ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (8, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ195 : Fin 3 → Fin 1
s₃₉ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 196: 路径 (8, 3, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ196 : Fin 1 → Fin 3 → Trit
A₃₉ₗ196 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ196 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ196 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ196 fzero fzero = refl
orth₃₉ₗ196 fzero (fsuc fzero) = refl
orth₃₉ₗ196 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ196 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ196 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ196 = line-bound≡ B₃₉ A₃₉ₗ196 9 refl

--   叶 197: 路径 (8, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ197 : Fin 3 → Fin 1
s₃₉ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 198: 路径 (8, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ198 : Fin 3 → Fin 1
s₃₉ₗ198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 199: 路径 (8, 3, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ199 : Fin 1 → Fin 3 → Trit
A₃₉ₗ199 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ199 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ199 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ199 fzero fzero = refl
orth₃₉ₗ199 fzero (fsuc fzero) = refl
orth₃₉ₗ199 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ199 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ199 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ199 = line-bound≡ B₃₉ A₃₉ₗ199 9 refl

--   叶 200: 路径 (8, 3, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ200 : Fin 3 → Fin 1
s₃₉ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 201: 路径 (8, 3, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ201 : Fin 3 → Fin 1
s₃₉ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (8, 3, 2, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ202 : Fin 1 → Fin 3 → Trit
A₃₉ₗ202 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ202 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ202 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ202 fzero fzero = refl
orth₃₉ₗ202 fzero (fsuc fzero) = refl
orth₃₉ₗ202 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ202 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ202 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ202 = line-bound≡ B₃₉ A₃₉ₗ202 9 refl

--   叶 203: 路径 (8, 3, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ203 : Fin 3 → Fin 1
s₃₉ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 204: 路径 (8, 3, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ204 : Fin 1 → Fin 3 → Trit
A₃₉ₗ204 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ204 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ204 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ204 fzero fzero = refl
orth₃₉ₗ204 fzero (fsuc fzero) = refl
orth₃₉ₗ204 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ204 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ204 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ204 = line-bound≡ B₃₉ A₃₉ₗ204 9 refl

--   叶 205: 路径 (8, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ205 : Fin 3 → Fin 1
s₃₉ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 206: 路径 (8, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ206 : Fin 3 → Fin 1
s₃₉ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 207: 路径 (8, 4, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ207 : Fin 1 → Fin 3 → Trit
A₃₉ₗ207 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ207 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ207 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ207 fzero fzero = refl
orth₃₉ₗ207 fzero (fsuc fzero) = refl
orth₃₉ₗ207 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ207 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ207 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ207 = line-bound≡ B₃₉ A₃₉ₗ207 9 refl

--   叶 208: 路径 (8, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ208 : Fin 3 → Fin 1
s₃₉ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 209: 路径 (8, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ209 : Fin 3 → Fin 1
s₃₉ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 210: 路径 (8, 4, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ210 : Fin 1 → Fin 3 → Trit
A₃₉ₗ210 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ210 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ210 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ210 fzero fzero = refl
orth₃₉ₗ210 fzero (fsuc fzero) = refl
orth₃₉ₗ210 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ210 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ210 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ210 = line-bound≡ B₃₉ A₃₉ₗ210 9 refl

--   叶 211: 路径 (8, 4, 2, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ211 : Fin 3 → Fin 1
s₃₉ₗ211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 212: 路径 (8, 4, 2, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ212 : Fin 3 → Fin 1
s₃₉ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 213: 路径 (8, 4, 2, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ213 : Fin 1 → Fin 3 → Trit
A₃₉ₗ213 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ213 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ213 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ213 fzero fzero = refl
orth₃₉ₗ213 fzero (fsuc fzero) = refl
orth₃₉ₗ213 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ213 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ213 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ213 = line-bound≡ B₃₉ A₃₉ₗ213 9 refl

--   叶 214: 路径 (8, 4, 2, 2, 2), 选格 [2, 3, 4], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ214 : Fin 3 → Fin 1
s₃₉ₗ214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 215: 路径 (8, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ215 : Fin 3 → Fin 1
s₃₉ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 216: 路径 (8, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ216 : Fin 3 → Fin 1
s₃₉ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 217: 路径 (8, 4, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ217 : Fin 1 → Fin 3 → Trit
A₃₉ₗ217 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ217 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ217 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ217 fzero fzero = refl
orth₃₉ₗ217 fzero (fsuc fzero) = refl
orth₃₉ₗ217 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ217 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ217 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ217 = line-bound≡ B₃₉ A₃₉ₗ217 9 refl

--   叶 218: 路径 (8, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ218 : Fin 3 → Fin 1
s₃₉ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 219: 路径 (8, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ219 : Fin 3 → Fin 1
s₃₉ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 220: 路径 (8, 4, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ220 : Fin 1 → Fin 3 → Trit
A₃₉ₗ220 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ220 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ220 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ220 fzero fzero = refl
orth₃₉ₗ220 fzero (fsuc fzero) = refl
orth₃₉ₗ220 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ220 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ220 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ220 = line-bound≡ B₃₉ A₃₉ₗ220 9 refl

--   叶 221: 路径 (8, 4, 3, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ221 : Fin 3 → Fin 1
s₃₉ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 222: 路径 (8, 4, 3, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ222 : Fin 3 → Fin 1
s₃₉ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 223: 路径 (8, 4, 3, 2, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ223 : Fin 1 → Fin 3 → Trit
A₃₉ₗ223 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ223 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ223 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ223 fzero fzero = refl
orth₃₉ₗ223 fzero (fsuc fzero) = refl
orth₃₉ₗ223 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ223 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ223 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ223 = line-bound≡ B₃₉ A₃₉ₗ223 9 refl

--   叶 224: 路径 (8, 4, 3, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ224 : Fin 3 → Fin 1
s₃₉ₗ224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 225: 路径 (8, 4, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ225 : Fin 1 → Fin 3 → Trit
A₃₉ₗ225 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ225 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ225 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ225 fzero fzero = refl
orth₃₉ₗ225 fzero (fsuc fzero) = refl
orth₃₉ₗ225 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ225 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ225 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ225 = line-bound≡ B₃₉ A₃₉ₗ225 9 refl

--   叶 226: 路径 (8, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ226 : Fin 3 → Fin 1
s₃₉ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 227: 路径 (8, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ227 : Fin 3 → Fin 1
s₃₉ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 228: 路径 (8, 4, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ228 : Fin 1 → Fin 3 → Trit
A₃₉ₗ228 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ228 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ228 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ228 fzero fzero = refl
orth₃₉ₗ228 fzero (fsuc fzero) = refl
orth₃₉ₗ228 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ228 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ228 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ228 = line-bound≡ B₃₉ A₃₉ₗ228 9 refl

--   叶 229: 路径 (8, 4, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ229 : Fin 3 → Fin 1
s₃₉ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 230: 路径 (8, 4, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ230 : Fin 3 → Fin 1
s₃₉ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 231: 路径 (8, 4, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ231 : Fin 1 → Fin 3 → Trit
A₃₉ₗ231 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ231 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ231 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ231 fzero fzero = refl
orth₃₉ₗ231 fzero (fsuc fzero) = refl
orth₃₉ₗ231 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ231 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ231 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ231 = line-bound≡ B₃₉ A₃₉ₗ231 9 refl

--   叶 232: 路径 (8, 4, 4, 2, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ232 : Fin 3 → Fin 1
s₃₉ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 233: 路径 (8, 4, 4, 2, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ233 : Fin 3 → Fin 1
s₃₉ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 234: 路径 (8, 4, 4, 2, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ234 : Fin 1 → Fin 3 → Trit
A₃₉ₗ234 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ234 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ234 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ234 fzero fzero = refl
orth₃₉ₗ234 fzero (fsuc fzero) = refl
orth₃₉ₗ234 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ234 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ234 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ234 = line-bound≡ B₃₉ A₃₉ₗ234 9 refl

--   叶 235: 路径 (8, 4, 4, 2, 2, 2), 选格 [3, 4, 5], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ235 : Fin 3 → Fin 1
s₃₉ₗ235 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 236: 路径 (8, 4, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ236 : Fin 3 → Fin 1
s₃₉ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 237: 路径 (8, 4, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ237 : Fin 3 → Fin 1
s₃₉ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 238: 路径 (8, 4, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ238 : Fin 1 → Fin 3 → Trit
A₃₉ₗ238 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ238 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ238 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ238 fzero fzero = refl
orth₃₉ₗ238 fzero (fsuc fzero) = refl
orth₃₉ₗ238 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ238 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ238 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ238 = line-bound≡ B₃₉ A₃₉ₗ238 9 refl

--   叶 239: 路径 (8, 4, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ239 : Fin 3 → Fin 1
s₃₉ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 240: 路径 (8, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ240 : Fin 3 → Fin 1
s₃₉ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 241: 路径 (8, 4, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ241 : Fin 1 → Fin 3 → Trit
A₃₉ₗ241 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ241 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ241 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ241 fzero fzero = refl
orth₃₉ₗ241 fzero (fsuc fzero) = refl
orth₃₉ₗ241 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ241 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ241 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ241 = line-bound≡ B₃₉ A₃₉ₗ241 9 refl

--   叶 242: 路径 (8, 4, 4, 3, 2, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ242 : Fin 3 → Fin 1
s₃₉ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 243: 路径 (8, 4, 4, 3, 2, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ243 : Fin 3 → Fin 1
s₃₉ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 244: 路径 (8, 4, 4, 3, 2, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ244 : Fin 1 → Fin 3 → Trit
A₃₉ₗ244 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ244 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ244 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ244 fzero fzero = refl
orth₃₉ₗ244 fzero (fsuc fzero) = refl
orth₃₉ₗ244 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ244 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ244 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ244 = line-bound≡ B₃₉ A₃₉ₗ244 9 refl

--   叶 245: 路径 (8, 4, 4, 3, 2, 2, 2), 选格 [4, 5, 6], 平面, 块 2; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ245 : Fin 3 → Fin 1
s₃₉ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 246: 路径 (8, 4, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ246 : Fin 1 → Fin 3 → Trit
A₃₉ₗ246 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ246 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ246 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ246 fzero fzero = refl
orth₃₉ₗ246 fzero (fsuc fzero) = refl
orth₃₉ₗ246 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ246 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ246 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ246 = line-bound≡ B₃₉ A₃₉ₗ246 9 refl

--   叶 247: 路径 (8, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ247 : Fin 3 → Fin 1
s₃₉ₗ247 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 248: 路径 (8, 5), 选格 [1], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ248 : Fin 1 → Fin 1
s₃₉ₗ248 = (λ { fzero → fzero })

--   叶 249: 路径 (8, 6), 选格 [1], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ249 : Fin 1 → Fin 1
s₃₉ₗ249 = (λ { fzero → fzero })

--   叶 250: 路径 (8, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ250 : Fin 3 → Fin 1
s₃₉ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 251: 路径 (8, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ251 : Fin 3 → Fin 1
s₃₉ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 252: 路径 (8, 7, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ252 : Fin 1 → Fin 3 → Trit
A₃₉ₗ252 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ252 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ252 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ252 fzero fzero = refl
orth₃₉ₗ252 fzero (fsuc fzero) = refl
orth₃₉ₗ252 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ252 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ252 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ252 = line-bound≡ B₃₉ A₃₉ₗ252 9 refl

--   叶 253: 路径 (8, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ253 : Fin 3 → Fin 1
s₃₉ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 254: 路径 (8, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ254 : Fin 3 → Fin 1
s₃₉ₗ254 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 255: 路径 (8, 7, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ255 : Fin 1 → Fin 3 → Trit
A₃₉ₗ255 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ255 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ255 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ255 fzero fzero = refl
orth₃₉ₗ255 fzero (fsuc fzero) = refl
orth₃₉ₗ255 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ255 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ255 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ255 = line-bound≡ B₃₉ A₃₉ₗ255 9 refl

--   叶 256: 路径 (8, 7, 2, 2), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ256 : Fin 1 → Fin 3 → Trit
A₃₉ₗ256 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ256 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ256 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ256 fzero fzero = refl
orth₃₉ₗ256 fzero (fsuc fzero) = refl
orth₃₉ₗ256 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ256 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ256 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ256 = line-bound≡ B₃₉ A₃₉ₗ256 9 refl

--   叶 257: 路径 (8, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ257 : Fin 3 → Fin 1
s₃₉ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 258: 路径 (8, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ258 : Fin 3 → Fin 1
s₃₉ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 259: 路径 (8, 7, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ259 : Fin 1 → Fin 3 → Trit
A₃₉ₗ259 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ259 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ259 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ259 fzero fzero = refl
orth₃₉ₗ259 fzero (fsuc fzero) = refl
orth₃₉ₗ259 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ259 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ259 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ259 = line-bound≡ B₃₉ A₃₉ₗ259 9 refl

--   叶 260: 路径 (8, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ260 : Fin 3 → Fin 1
s₃₉ₗ260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 261: 路径 (8, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ261 : Fin 3 → Fin 1
s₃₉ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 262: 路径 (8, 7, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ262 : Fin 1 → Fin 3 → Trit
A₃₉ₗ262 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ262 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ262 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ262 fzero fzero = refl
orth₃₉ₗ262 fzero (fsuc fzero) = refl
orth₃₉ₗ262 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ262 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ262 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ262 = line-bound≡ B₃₉ A₃₉ₗ262 9 refl

--   叶 263: 路径 (8, 7, 3, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ263 : Fin 1 → Fin 3 → Trit
A₃₉ₗ263 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ263 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ263 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ263 fzero fzero = refl
orth₃₉ₗ263 fzero (fsuc fzero) = refl
orth₃₉ₗ263 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ263 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ263 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ263 = line-bound≡ B₃₉ A₃₉ₗ263 9 refl

--   叶 264: 路径 (8, 7, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ264 : Fin 1 → Fin 3 → Trit
A₃₉ₗ264 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ264 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ264 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ264 fzero fzero = refl
orth₃₉ₗ264 fzero (fsuc fzero) = refl
orth₃₉ₗ264 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ264 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ264 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ264 = line-bound≡ B₃₉ A₃₉ₗ264 9 refl

--   叶 265: 路径 (8, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ265 : Fin 3 → Fin 1
s₃₉ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 266: 路径 (8, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ266 : Fin 3 → Fin 1
s₃₉ₗ266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 267: 路径 (8, 7, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ267 : Fin 1 → Fin 3 → Trit
A₃₉ₗ267 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ267 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ267 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ267 fzero fzero = refl
orth₃₉ₗ267 fzero (fsuc fzero) = refl
orth₃₉ₗ267 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ267 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ267 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ267 = line-bound≡ B₃₉ A₃₉ₗ267 9 refl

--   叶 268: 路径 (8, 7, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ268 : Fin 3 → Fin 1
s₃₉ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 269: 路径 (8, 7, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ269 : Fin 3 → Fin 1
s₃₉ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 270: 路径 (8, 7, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ270 : Fin 1 → Fin 3 → Trit
A₃₉ₗ270 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ270 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ270 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ270 fzero fzero = refl
orth₃₉ₗ270 fzero (fsuc fzero) = refl
orth₃₉ₗ270 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ270 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ270 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ270 = line-bound≡ B₃₉ A₃₉ₗ270 9 refl

--   叶 271: 路径 (8, 7, 4, 2, 2), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ271 : Fin 1 → Fin 3 → Trit
A₃₉ₗ271 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ271 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ271 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ271 fzero fzero = refl
orth₃₉ₗ271 fzero (fsuc fzero) = refl
orth₃₉ₗ271 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ271 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ271 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ271 = line-bound≡ B₃₉ A₃₉ₗ271 9 refl

--   叶 272: 路径 (8, 7, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ272 : Fin 3 → Fin 1
s₃₉ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 273: 路径 (8, 7, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ273 : Fin 3 → Fin 1
s₃₉ₗ273 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 274: 路径 (8, 7, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ274 : Fin 1 → Fin 3 → Trit
A₃₉ₗ274 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ274 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ274 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ274 fzero fzero = refl
orth₃₉ₗ274 fzero (fsuc fzero) = refl
orth₃₉ₗ274 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ274 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ274 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ274 = line-bound≡ B₃₉ A₃₉ₗ274 9 refl

--   叶 275: 路径 (8, 7, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ275 : Fin 3 → Fin 1
s₃₉ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 276: 路径 (8, 7, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ276 : Fin 3 → Fin 1
s₃₉ₗ276 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 277: 路径 (8, 7, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ277 : Fin 1 → Fin 3 → Trit
A₃₉ₗ277 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ277 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ277 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ277 fzero fzero = refl
orth₃₉ₗ277 fzero (fsuc fzero) = refl
orth₃₉ₗ277 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ277 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ277 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ277 = line-bound≡ B₃₉ A₃₉ₗ277 9 refl

--   叶 278: 路径 (8, 7, 4, 3, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ278 : Fin 1 → Fin 3 → Trit
A₃₉ₗ278 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ278 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ278 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ278 fzero fzero = refl
orth₃₉ₗ278 fzero (fsuc fzero) = refl
orth₃₉ₗ278 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ278 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ278 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ278 = line-bound≡ B₃₉ A₃₉ₗ278 9 refl

--   叶 279: 路径 (8, 7, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ279 : Fin 1 → Fin 3 → Trit
A₃₉ₗ279 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ279 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ279 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ279 fzero fzero = refl
orth₃₉ₗ279 fzero (fsuc fzero) = refl
orth₃₉ₗ279 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ279 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ279 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ279 = line-bound≡ B₃₉ A₃₉ₗ279 9 refl

--   叶 280: 路径 (8, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ280 : Fin 3 → Fin 1
s₃₉ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 281: 路径 (8, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ281 : Fin 3 → Fin 1
s₃₉ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 282: 路径 (8, 7, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ282 : Fin 1 → Fin 3 → Trit
A₃₉ₗ282 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ282 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ282 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ282 fzero fzero = refl
orth₃₉ₗ282 fzero (fsuc fzero) = refl
orth₃₉ₗ282 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ282 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ282 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ282 = line-bound≡ B₃₉ A₃₉ₗ282 9 refl

--   叶 283: 路径 (8, 7, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ283 : Fin 3 → Fin 1
s₃₉ₗ283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 284: 路径 (8, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ284 : Fin 3 → Fin 1
s₃₉ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 285: 路径 (8, 7, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ285 : Fin 1 → Fin 3 → Trit
A₃₉ₗ285 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ285 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ285 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ285 fzero fzero = refl
orth₃₉ₗ285 fzero (fsuc fzero) = refl
orth₃₉ₗ285 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ285 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ285 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ285 = line-bound≡ B₃₉ A₃₉ₗ285 9 refl

--   叶 286: 路径 (8, 7, 4, 4, 2, 2), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ286 : Fin 1 → Fin 3 → Trit
A₃₉ₗ286 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ286 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ286 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ286 fzero fzero = refl
orth₃₉ₗ286 fzero (fsuc fzero) = refl
orth₃₉ₗ286 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ286 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ286 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ286 = line-bound≡ B₃₉ A₃₉ₗ286 9 refl

--   叶 287: 路径 (8, 7, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ287 : Fin 3 → Fin 1
s₃₉ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 288: 路径 (8, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ288 : Fin 3 → Fin 1
s₃₉ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 289: 路径 (8, 7, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ289 : Fin 1 → Fin 3 → Trit
A₃₉ₗ289 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ289 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ289 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ289 fzero fzero = refl
orth₃₉ₗ289 fzero (fsuc fzero) = refl
orth₃₉ₗ289 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ289 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ289 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ289 = line-bound≡ B₃₉ A₃₉ₗ289 9 refl

--   叶 290: 路径 (8, 7, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ290 : Fin 3 → Fin 1
s₃₉ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 291: 路径 (8, 7, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ291 : Fin 3 → Fin 1
s₃₉ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 292: 路径 (8, 7, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ292 : Fin 1 → Fin 3 → Trit
A₃₉ₗ292 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ292 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ292 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ292 fzero fzero = refl
orth₃₉ₗ292 fzero (fsuc fzero) = refl
orth₃₉ₗ292 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ292 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ292 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ292 = line-bound≡ B₃₉ A₃₉ₗ292 9 refl

--   叶 293: 路径 (8, 7, 4, 4, 3, 2, 2), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ293 : Fin 1 → Fin 3 → Trit
A₃₉ₗ293 fzero = vec₃ T₂ T₁ T₁
orth₃₉ₗ293 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ293 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ293 fzero fzero = refl
orth₃₉ₗ293 fzero (fsuc fzero) = refl
orth₃₉ₗ293 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ293 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ293 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ293 = line-bound≡ B₃₉ A₃₉ₗ293 9 refl

--   叶 294: 路径 (8, 7, 4, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ294 : Fin 1 → Fin 3 → Trit
A₃₉ₗ294 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ294 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ294 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ294 fzero fzero = refl
orth₃₉ₗ294 fzero (fsuc fzero) = refl
orth₃₉ₗ294 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ294 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ294 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ294 = line-bound≡ B₃₉ A₃₉ₗ294 9 refl

--   叶 295: 路径 (8, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ295 : Fin 3 → Fin 1
s₃₉ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 296: 路径 (8, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ296 : Fin 1 → Fin 1
s₃₉ₗ296 = (λ { fzero → fzero })

--   叶 297: 路径 (8, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ297 : Fin 1 → Fin 1
s₃₉ₗ297 = (λ { fzero → fzero })

--   叶 298: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ298 : Fin 2 → Fin 1
s₃₉ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 299: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ299 : Fin 2 → Fin 1
s₃₉ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₉k₀t₈ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
sub₃₉k₀t₈ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ297 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ296 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ294 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ294 9 hyp₃₉ₗ294 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ293 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ293 9 hyp₃₉ₗ293 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ292 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ292 9 hyp₃₉ₗ292 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ289 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ289 9 hyp₃₉ₗ289 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ286 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ286 9 hyp₃₉ₗ286 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ285 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ285 9 hyp₃₉ₗ285 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ282 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ282 9 hyp₃₉ₗ282 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ279 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ279 9 hyp₃₉ₗ279 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ278 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ278 9 hyp₃₉ₗ278 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ277 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ277 9 hyp₃₉ₗ277 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ276 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ274 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ274 9 hyp₃₉ₗ274 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ273 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ271 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ271 9 hyp₃₉ₗ271 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ270 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ270 9 hyp₃₉ₗ270 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ267 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ267 9 hyp₃₉ₗ267 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ264 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ264 9 hyp₃₉ₗ264 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ263 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ263 9 hyp₃₉ₗ263 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ262 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ262 9 hyp₃₉ₗ262 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ259 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ259 9 hyp₃₉ₗ259 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ256 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ256 9 hyp₃₉ₗ256 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ255 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ255 9 hyp₃₉ₗ255 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ254 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ252 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ252 9 hyp₃₉ₗ252 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ249 (λ { fzero → refl }) ≤-refl)
     , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ248 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ247 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ246 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ246 9 hyp₃₉ₗ246 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ244 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ244 9 hyp₃₉ₗ244 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ241 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ241 9 hyp₃₉ₗ241 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ238 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ238 9 hyp₃₉ₗ238 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ235 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ234 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ234 9 hyp₃₉ₗ234 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ231 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ231 9 hyp₃₉ₗ231 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ228 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ228 9 hyp₃₉ₗ228 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ225 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ225 9 hyp₃₉ₗ225 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ223 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ223 9 hyp₃₉ₗ223 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ220 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ220 9 hyp₃₉ₗ220 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ217 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ217 9 hyp₃₉ₗ217 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ213 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ213 9 hyp₃₉ₗ213 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ210 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ210 9 hyp₃₉ₗ210 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ207 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ207 9 hyp₃₉ₗ207 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ204 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ204 9 hyp₃₉ₗ204 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ202 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ202 9 hyp₃₉ₗ202 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ199 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ199 9 hyp₃₉ₗ199 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ196 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ196 9 hyp₃₉ₗ196 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ2 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ193 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ192 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ192 9 hyp₃₉ₗ192 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ189 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ189 9 hyp₃₉ₗ189 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ186 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ186 9 hyp₃₉ₗ186 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 9: 路径 (9), 217 片叶子
--   叶 300: 路径 (9, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ300 : Fin 3 → Fin 1
s₃₉ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 301: 路径 (9, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ301 : Fin 3 → Fin 1
s₃₉ₗ301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 302: 路径 (9, 1, 1), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ302 : Fin 1 → Fin 3 → Trit
A₃₉ₗ302 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ302 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ302 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ302 fzero fzero = refl
orth₃₉ₗ302 fzero (fsuc fzero) = refl
orth₃₉ₗ302 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ302 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ302 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ302 = line-bound≡ B₃₉ A₃₉ₗ302 9 refl

--   叶 303: 路径 (9, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ303 : Fin 3 → Fin 1
s₃₉ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 304: 路径 (9, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ304 : Fin 3 → Fin 1
s₃₉ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 305: 路径 (9, 2, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ305 : Fin 1 → Fin 3 → Trit
A₃₉ₗ305 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ305 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ305 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ305 fzero fzero = refl
orth₃₉ₗ305 fzero (fsuc fzero) = refl
orth₃₉ₗ305 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ305 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ305 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ305 = line-bound≡ B₃₉ A₃₉ₗ305 9 refl

--   叶 306: 路径 (9, 2, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ306 : Fin 1 → Fin 3 → Trit
A₃₉ₗ306 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ306 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ306 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ306 fzero fzero = refl
orth₃₉ₗ306 fzero (fsuc fzero) = refl
orth₃₉ₗ306 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ306 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ306 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ306 = line-bound≡ B₃₉ A₃₉ₗ306 9 refl

--   叶 307: 路径 (9, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ307 : Fin 3 → Fin 1
s₃₉ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 308: 路径 (9, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ308 : Fin 3 → Fin 1
s₃₉ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 309: 路径 (9, 3, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ309 : Fin 1 → Fin 3 → Trit
A₃₉ₗ309 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ309 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ309 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ309 fzero fzero = refl
orth₃₉ₗ309 fzero (fsuc fzero) = refl
orth₃₉ₗ309 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ309 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ309 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ309 = line-bound≡ B₃₉ A₃₉ₗ309 9 refl

--   叶 310: 路径 (9, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ310 : Fin 3 → Fin 1
s₃₉ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 311: 路径 (9, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ311 : Fin 3 → Fin 1
s₃₉ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 312: 路径 (9, 3, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ312 : Fin 1 → Fin 3 → Trit
A₃₉ₗ312 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ312 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ312 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ312 fzero fzero = refl
orth₃₉ₗ312 fzero (fsuc fzero) = refl
orth₃₉ₗ312 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ312 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ312 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ312 = line-bound≡ B₃₉ A₃₉ₗ312 9 refl

--   叶 313: 路径 (9, 3, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ313 : Fin 1 → Fin 3 → Trit
A₃₉ₗ313 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ313 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ313 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ313 fzero fzero = refl
orth₃₉ₗ313 fzero (fsuc fzero) = refl
orth₃₉ₗ313 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ313 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ313 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ313 = line-bound≡ B₃₉ A₃₉ₗ313 9 refl

--   叶 314: 路径 (9, 3, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ314 : Fin 3 → Fin 1
s₃₉ₗ314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 315: 路径 (9, 3, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ315 : Fin 3 → Fin 1
s₃₉ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 316: 路径 (9, 3, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ316 : Fin 1 → Fin 3 → Trit
A₃₉ₗ316 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ316 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ316 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ316 fzero fzero = refl
orth₃₉ₗ316 fzero (fsuc fzero) = refl
orth₃₉ₗ316 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ316 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ316 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ316 = line-bound≡ B₃₉ A₃₉ₗ316 9 refl

--   叶 317: 路径 (9, 3, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ317 : Fin 3 → Fin 1
s₃₉ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 318: 路径 (9, 3, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ318 : Fin 3 → Fin 1
s₃₉ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 319: 路径 (9, 3, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ319 : Fin 1 → Fin 3 → Trit
A₃₉ₗ319 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ319 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ319 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ319 fzero fzero = refl
orth₃₉ₗ319 fzero (fsuc fzero) = refl
orth₃₉ₗ319 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ319 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ319 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ319 = line-bound≡ B₃₉ A₃₉ₗ319 9 refl

--   叶 320: 路径 (9, 3, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ320 : Fin 1 → Fin 3 → Trit
A₃₉ₗ320 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ320 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ320 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ320 fzero fzero = refl
orth₃₉ₗ320 fzero (fsuc fzero) = refl
orth₃₉ₗ320 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ320 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ320 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ320 = line-bound≡ B₃₉ A₃₉ₗ320 9 refl

--   叶 321: 路径 (9, 3, 3, 3), 选格 [1, 2, 3], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ321 : Fin 3 → Fin 1
s₃₉ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 322: 路径 (9, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ322 : Fin 3 → Fin 1
s₃₉ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 323: 路径 (9, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ323 : Fin 3 → Fin 1
s₃₉ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 324: 路径 (9, 4, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ324 : Fin 1 → Fin 3 → Trit
A₃₉ₗ324 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ324 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ324 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ324 fzero fzero = refl
orth₃₉ₗ324 fzero (fsuc fzero) = refl
orth₃₉ₗ324 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ324 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ324 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ324 = line-bound≡ B₃₉ A₃₉ₗ324 9 refl

--   叶 325: 路径 (9, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ325 : Fin 3 → Fin 1
s₃₉ₗ325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 326: 路径 (9, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ326 : Fin 3 → Fin 1
s₃₉ₗ326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 327: 路径 (9, 4, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ327 : Fin 1 → Fin 3 → Trit
A₃₉ₗ327 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ327 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ327 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ327 fzero fzero = refl
orth₃₉ₗ327 fzero (fsuc fzero) = refl
orth₃₉ₗ327 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ327 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ327 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ327 = line-bound≡ B₃₉ A₃₉ₗ327 9 refl

--   叶 328: 路径 (9, 4, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ328 : Fin 1 → Fin 3 → Trit
A₃₉ₗ328 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ328 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ328 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ328 fzero fzero = refl
orth₃₉ₗ328 fzero (fsuc fzero) = refl
orth₃₉ₗ328 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ328 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ328 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ328 = line-bound≡ B₃₉ A₃₉ₗ328 9 refl

--   叶 329: 路径 (9, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ329 : Fin 3 → Fin 1
s₃₉ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 330: 路径 (9, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ330 : Fin 3 → Fin 1
s₃₉ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 331: 路径 (9, 4, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ331 : Fin 1 → Fin 3 → Trit
A₃₉ₗ331 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ331 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ331 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ331 fzero fzero = refl
orth₃₉ₗ331 fzero (fsuc fzero) = refl
orth₃₉ₗ331 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ331 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ331 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ331 = line-bound≡ B₃₉ A₃₉ₗ331 9 refl

--   叶 332: 路径 (9, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ332 : Fin 3 → Fin 1
s₃₉ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 333: 路径 (9, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ333 : Fin 3 → Fin 1
s₃₉ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 334: 路径 (9, 4, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ334 : Fin 1 → Fin 3 → Trit
A₃₉ₗ334 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ334 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ334 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ334 fzero fzero = refl
orth₃₉ₗ334 fzero (fsuc fzero) = refl
orth₃₉ₗ334 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ334 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ334 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ334 = line-bound≡ B₃₉ A₃₉ₗ334 9 refl

--   叶 335: 路径 (9, 4, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ335 : Fin 1 → Fin 3 → Trit
A₃₉ₗ335 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ335 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ335 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ335 fzero fzero = refl
orth₃₉ₗ335 fzero (fsuc fzero) = refl
orth₃₉ₗ335 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ335 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ335 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ335 = line-bound≡ B₃₉ A₃₉ₗ335 9 refl

--   叶 336: 路径 (9, 4, 3, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ336 : Fin 3 → Fin 1
s₃₉ₗ336 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 337: 路径 (9, 4, 3, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ337 : Fin 3 → Fin 1
s₃₉ₗ337 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 338: 路径 (9, 4, 3, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ338 : Fin 1 → Fin 3 → Trit
A₃₉ₗ338 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ338 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ338 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ338 fzero fzero = refl
orth₃₉ₗ338 fzero (fsuc fzero) = refl
orth₃₉ₗ338 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ338 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ338 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ338 = line-bound≡ B₃₉ A₃₉ₗ338 9 refl

--   叶 339: 路径 (9, 4, 3, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ339 : Fin 3 → Fin 1
s₃₉ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 340: 路径 (9, 4, 3, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ340 : Fin 3 → Fin 1
s₃₉ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 341: 路径 (9, 4, 3, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ341 : Fin 1 → Fin 3 → Trit
A₃₉ₗ341 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ341 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ341 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ341 fzero fzero = refl
orth₃₉ₗ341 fzero (fsuc fzero) = refl
orth₃₉ₗ341 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ341 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ341 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ341 = line-bound≡ B₃₉ A₃₉ₗ341 9 refl

--   叶 342: 路径 (9, 4, 3, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ342 : Fin 1 → Fin 3 → Trit
A₃₉ₗ342 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ342 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ342 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ342 fzero fzero = refl
orth₃₉ₗ342 fzero (fsuc fzero) = refl
orth₃₉ₗ342 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ342 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ342 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ342 = line-bound≡ B₃₉ A₃₉ₗ342 9 refl

--   叶 343: 路径 (9, 4, 3, 3, 3), 选格 [2, 3, 4], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ343 : Fin 3 → Fin 1
s₃₉ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 344: 路径 (9, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ344 : Fin 3 → Fin 1
s₃₉ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 345: 路径 (9, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ345 : Fin 3 → Fin 1
s₃₉ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 346: 路径 (9, 4, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ346 : Fin 1 → Fin 3 → Trit
A₃₉ₗ346 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ346 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ346 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ346 fzero fzero = refl
orth₃₉ₗ346 fzero (fsuc fzero) = refl
orth₃₉ₗ346 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ346 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ346 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ346 = line-bound≡ B₃₉ A₃₉ₗ346 9 refl

--   叶 347: 路径 (9, 4, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ347 : Fin 3 → Fin 1
s₃₉ₗ347 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 348: 路径 (9, 4, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ348 : Fin 3 → Fin 1
s₃₉ₗ348 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 349: 路径 (9, 4, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ349 : Fin 1 → Fin 3 → Trit
A₃₉ₗ349 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ349 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ349 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ349 fzero fzero = refl
orth₃₉ₗ349 fzero (fsuc fzero) = refl
orth₃₉ₗ349 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ349 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ349 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ349 = line-bound≡ B₃₉ A₃₉ₗ349 9 refl

--   叶 350: 路径 (9, 4, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ350 : Fin 1 → Fin 3 → Trit
A₃₉ₗ350 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ350 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ350 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ350 fzero fzero = refl
orth₃₉ₗ350 fzero (fsuc fzero) = refl
orth₃₉ₗ350 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ350 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ350 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ350 = line-bound≡ B₃₉ A₃₉ₗ350 9 refl

--   叶 351: 路径 (9, 4, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ351 : Fin 3 → Fin 1
s₃₉ₗ351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 352: 路径 (9, 4, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ352 : Fin 3 → Fin 1
s₃₉ₗ352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 353: 路径 (9, 4, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ353 : Fin 1 → Fin 3 → Trit
A₃₉ₗ353 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ353 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ353 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ353 fzero fzero = refl
orth₃₉ₗ353 fzero (fsuc fzero) = refl
orth₃₉ₗ353 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ353 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ353 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ353 = line-bound≡ B₃₉ A₃₉ₗ353 9 refl

--   叶 354: 路径 (9, 4, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ354 : Fin 3 → Fin 1
s₃₉ₗ354 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 355: 路径 (9, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ355 : Fin 3 → Fin 1
s₃₉ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 356: 路径 (9, 4, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ356 : Fin 1 → Fin 3 → Trit
A₃₉ₗ356 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ356 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ356 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ356 fzero fzero = refl
orth₃₉ₗ356 fzero (fsuc fzero) = refl
orth₃₉ₗ356 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ356 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ356 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ356 = line-bound≡ B₃₉ A₃₉ₗ356 9 refl

--   叶 357: 路径 (9, 4, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ357 : Fin 1 → Fin 3 → Trit
A₃₉ₗ357 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ357 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ357 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ357 fzero fzero = refl
orth₃₉ₗ357 fzero (fsuc fzero) = refl
orth₃₉ₗ357 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ357 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ357 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ357 = line-bound≡ B₃₉ A₃₉ₗ357 9 refl

--   叶 358: 路径 (9, 4, 4, 3, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ358 : Fin 3 → Fin 1
s₃₉ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 359: 路径 (9, 4, 4, 3, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ359 : Fin 3 → Fin 1
s₃₉ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 360: 路径 (9, 4, 4, 3, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ360 : Fin 1 → Fin 3 → Trit
A₃₉ₗ360 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ360 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ360 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ360 fzero fzero = refl
orth₃₉ₗ360 fzero (fsuc fzero) = refl
orth₃₉ₗ360 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ360 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ360 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ360 = line-bound≡ B₃₉ A₃₉ₗ360 9 refl

--   叶 361: 路径 (9, 4, 4, 3, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ361 : Fin 3 → Fin 1
s₃₉ₗ361 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 362: 路径 (9, 4, 4, 3, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ362 : Fin 3 → Fin 1
s₃₉ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 363: 路径 (9, 4, 4, 3, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ363 : Fin 1 → Fin 3 → Trit
A₃₉ₗ363 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ363 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ363 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ363 fzero fzero = refl
orth₃₉ₗ363 fzero (fsuc fzero) = refl
orth₃₉ₗ363 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ363 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ363 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ363 = line-bound≡ B₃₉ A₃₉ₗ363 9 refl

--   叶 364: 路径 (9, 4, 4, 3, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ364 : Fin 1 → Fin 3 → Trit
A₃₉ₗ364 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ364 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ364 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ364 fzero fzero = refl
orth₃₉ₗ364 fzero (fsuc fzero) = refl
orth₃₉ₗ364 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ364 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ364 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ364 = line-bound≡ B₃₉ A₃₉ₗ364 9 refl

--   叶 365: 路径 (9, 4, 4, 3, 3, 3), 选格 [3, 4, 5], 平面, 块 3; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ365 : Fin 3 → Fin 1
s₃₉ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 366: 路径 (9, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ366 : Fin 3 → Fin 1
s₃₉ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 367: 路径 (9, 5), 选格 [1], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ367 : Fin 1 → Fin 1
s₃₉ₗ367 = (λ { fzero → fzero })

--   叶 368: 路径 (9, 6), 选格 [1], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ368 : Fin 1 → Fin 1
s₃₉ₗ368 = (λ { fzero → fzero })

--   叶 369: 路径 (9, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ369 : Fin 3 → Fin 1
s₃₉ₗ369 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 370: 路径 (9, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ370 : Fin 3 → Fin 1
s₃₉ₗ370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 371: 路径 (9, 7, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ371 : Fin 1 → Fin 3 → Trit
A₃₉ₗ371 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ371 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ371 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ371 fzero fzero = refl
orth₃₉ₗ371 fzero (fsuc fzero) = refl
orth₃₉ₗ371 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ371 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ371 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ371 = line-bound≡ B₃₉ A₃₉ₗ371 9 refl

--   叶 372: 路径 (9, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ372 : Fin 3 → Fin 1
s₃₉ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 373: 路径 (9, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ373 : Fin 3 → Fin 1
s₃₉ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 374: 路径 (9, 7, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ374 : Fin 1 → Fin 3 → Trit
A₃₉ₗ374 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ374 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ374 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ374 fzero fzero = refl
orth₃₉ₗ374 fzero (fsuc fzero) = refl
orth₃₉ₗ374 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ374 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ374 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ374 = line-bound≡ B₃₉ A₃₉ₗ374 9 refl

--   叶 375: 路径 (9, 7, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ375 : Fin 1 → Fin 3 → Trit
A₃₉ₗ375 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ375 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ375 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ375 fzero fzero = refl
orth₃₉ₗ375 fzero (fsuc fzero) = refl
orth₃₉ₗ375 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ375 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ375 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ375 = line-bound≡ B₃₉ A₃₉ₗ375 9 refl

--   叶 376: 路径 (9, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ376 : Fin 3 → Fin 1
s₃₉ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 377: 路径 (9, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ377 : Fin 3 → Fin 1
s₃₉ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 378: 路径 (9, 7, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ378 : Fin 1 → Fin 3 → Trit
A₃₉ₗ378 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ378 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ378 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ378 fzero fzero = refl
orth₃₉ₗ378 fzero (fsuc fzero) = refl
orth₃₉ₗ378 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ378 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ378 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ378 = line-bound≡ B₃₉ A₃₉ₗ378 9 refl

--   叶 379: 路径 (9, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ379 : Fin 3 → Fin 1
s₃₉ₗ379 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 380: 路径 (9, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ380 : Fin 3 → Fin 1
s₃₉ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 381: 路径 (9, 7, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ381 : Fin 1 → Fin 3 → Trit
A₃₉ₗ381 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ381 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ381 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ381 fzero fzero = refl
orth₃₉ₗ381 fzero (fsuc fzero) = refl
orth₃₉ₗ381 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ381 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ381 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ381 = line-bound≡ B₃₉ A₃₉ₗ381 9 refl

--   叶 382: 路径 (9, 7, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ382 : Fin 1 → Fin 3 → Trit
A₃₉ₗ382 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ382 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ382 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ382 fzero fzero = refl
orth₃₉ₗ382 fzero (fsuc fzero) = refl
orth₃₉ₗ382 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ382 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ382 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ382 = line-bound≡ B₃₉ A₃₉ₗ382 9 refl

--   叶 383: 路径 (9, 7, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ383 : Fin 1 → Fin 3 → Trit
A₃₉ₗ383 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ383 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ383 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ383 fzero fzero = refl
orth₃₉ₗ383 fzero (fsuc fzero) = refl
orth₃₉ₗ383 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ383 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ383 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ383 = line-bound≡ B₃₉ A₃₉ₗ383 9 refl

--   叶 384: 路径 (9, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ384 : Fin 3 → Fin 1
s₃₉ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 385: 路径 (9, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ385 : Fin 3 → Fin 1
s₃₉ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 386: 路径 (9, 7, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ386 : Fin 1 → Fin 3 → Trit
A₃₉ₗ386 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ386 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ386 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ386 fzero fzero = refl
orth₃₉ₗ386 fzero (fsuc fzero) = refl
orth₃₉ₗ386 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ386 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ386 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ386 = line-bound≡ B₃₉ A₃₉ₗ386 9 refl

--   叶 387: 路径 (9, 7, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ387 : Fin 3 → Fin 1
s₃₉ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 388: 路径 (9, 7, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ388 : Fin 3 → Fin 1
s₃₉ₗ388 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 389: 路径 (9, 7, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ389 : Fin 1 → Fin 3 → Trit
A₃₉ₗ389 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ389 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ389 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ389 fzero fzero = refl
orth₃₉ₗ389 fzero (fsuc fzero) = refl
orth₃₉ₗ389 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ389 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ389 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ389 = line-bound≡ B₃₉ A₃₉ₗ389 9 refl

--   叶 390: 路径 (9, 7, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ390 : Fin 1 → Fin 3 → Trit
A₃₉ₗ390 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ390 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ390 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ390 fzero fzero = refl
orth₃₉ₗ390 fzero (fsuc fzero) = refl
orth₃₉ₗ390 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ390 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ390 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ390 = line-bound≡ B₃₉ A₃₉ₗ390 9 refl

--   叶 391: 路径 (9, 7, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ391 : Fin 3 → Fin 1
s₃₉ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 392: 路径 (9, 7, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ392 : Fin 3 → Fin 1
s₃₉ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 393: 路径 (9, 7, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ393 : Fin 1 → Fin 3 → Trit
A₃₉ₗ393 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ393 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ393 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ393 fzero fzero = refl
orth₃₉ₗ393 fzero (fsuc fzero) = refl
orth₃₉ₗ393 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ393 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ393 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ393 = line-bound≡ B₃₉ A₃₉ₗ393 9 refl

--   叶 394: 路径 (9, 7, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ394 : Fin 3 → Fin 1
s₃₉ₗ394 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 395: 路径 (9, 7, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ395 : Fin 3 → Fin 1
s₃₉ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 396: 路径 (9, 7, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ396 : Fin 1 → Fin 3 → Trit
A₃₉ₗ396 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ396 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ396 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ396 fzero fzero = refl
orth₃₉ₗ396 fzero (fsuc fzero) = refl
orth₃₉ₗ396 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ396 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ396 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ396 = line-bound≡ B₃₉ A₃₉ₗ396 9 refl

--   叶 397: 路径 (9, 7, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ397 : Fin 1 → Fin 3 → Trit
A₃₉ₗ397 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ397 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ397 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ397 fzero fzero = refl
orth₃₉ₗ397 fzero (fsuc fzero) = refl
orth₃₉ₗ397 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ397 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ397 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ397 = line-bound≡ B₃₉ A₃₉ₗ397 9 refl

--   叶 398: 路径 (9, 7, 4, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ398 : Fin 1 → Fin 3 → Trit
A₃₉ₗ398 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ398 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ398 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ398 fzero fzero = refl
orth₃₉ₗ398 fzero (fsuc fzero) = refl
orth₃₉ₗ398 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ398 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ398 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ398 = line-bound≡ B₃₉ A₃₉ₗ398 9 refl

--   叶 399: 路径 (9, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ399 : Fin 3 → Fin 1
s₃₉ₗ399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 400: 路径 (9, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ400 : Fin 3 → Fin 1
s₃₉ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 401: 路径 (9, 7, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ401 : Fin 1 → Fin 3 → Trit
A₃₉ₗ401 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ401 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ401 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ401 fzero fzero = refl
orth₃₉ₗ401 fzero (fsuc fzero) = refl
orth₃₉ₗ401 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ401 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ401 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ401 = line-bound≡ B₃₉ A₃₉ₗ401 9 refl

--   叶 402: 路径 (9, 7, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ402 : Fin 3 → Fin 1
s₃₉ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 403: 路径 (9, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ403 : Fin 3 → Fin 1
s₃₉ₗ403 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 404: 路径 (9, 7, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ404 : Fin 1 → Fin 3 → Trit
A₃₉ₗ404 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ404 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ404 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ404 fzero fzero = refl
orth₃₉ₗ404 fzero (fsuc fzero) = refl
orth₃₉ₗ404 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ404 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ404 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ404 = line-bound≡ B₃₉ A₃₉ₗ404 9 refl

--   叶 405: 路径 (9, 7, 4, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ405 : Fin 1 → Fin 3 → Trit
A₃₉ₗ405 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ405 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ405 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ405 fzero fzero = refl
orth₃₉ₗ405 fzero (fsuc fzero) = refl
orth₃₉ₗ405 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ405 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ405 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ405 = line-bound≡ B₃₉ A₃₉ₗ405 9 refl

--   叶 406: 路径 (9, 7, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ406 : Fin 3 → Fin 1
s₃₉ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 407: 路径 (9, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ407 : Fin 3 → Fin 1
s₃₉ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 408: 路径 (9, 7, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ408 : Fin 1 → Fin 3 → Trit
A₃₉ₗ408 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ408 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ408 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ408 fzero fzero = refl
orth₃₉ₗ408 fzero (fsuc fzero) = refl
orth₃₉ₗ408 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ408 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ408 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ408 = line-bound≡ B₃₉ A₃₉ₗ408 9 refl

--   叶 409: 路径 (9, 7, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ409 : Fin 3 → Fin 1
s₃₉ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 410: 路径 (9, 7, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ410 : Fin 3 → Fin 1
s₃₉ₗ410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 411: 路径 (9, 7, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ411 : Fin 1 → Fin 3 → Trit
A₃₉ₗ411 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ411 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ411 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ411 fzero fzero = refl
orth₃₉ₗ411 fzero (fsuc fzero) = refl
orth₃₉ₗ411 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ411 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ411 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ411 = line-bound≡ B₃₉ A₃₉ₗ411 9 refl

--   叶 412: 路径 (9, 7, 4, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ412 : Fin 1 → Fin 3 → Trit
A₃₉ₗ412 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ412 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ412 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ412 fzero fzero = refl
orth₃₉ₗ412 fzero (fsuc fzero) = refl
orth₃₉ₗ412 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ412 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ412 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ412 = line-bound≡ B₃₉ A₃₉ₗ412 9 refl

--   叶 413: 路径 (9, 7, 4, 4, 3, 3), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ413 : Fin 1 → Fin 3 → Trit
A₃₉ₗ413 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ413 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ413 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ413 fzero fzero = refl
orth₃₉ₗ413 fzero (fsuc fzero) = refl
orth₃₉ₗ413 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ413 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ413 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ413 = line-bound≡ B₃₉ A₃₉ₗ413 9 refl

--   叶 414: 路径 (9, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ414 : Fin 3 → Fin 1
s₃₉ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 415: 路径 (9, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ415 : Fin 1 → Fin 1
s₃₉ₗ415 = (λ { fzero → fzero })

--   叶 416: 路径 (9, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ416 : Fin 1 → Fin 1
s₃₉ₗ416 = (λ { fzero → fzero })

--   叶 417: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ417 : Fin 2 → Fin 1
s₃₉ₗ417 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 418: 路径 (9, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ418 : Fin 3 → Fin 1
s₃₉ₗ418 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 419: 路径 (9, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ419 : Fin 3 → Fin 1
s₃₉ₗ419 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 420: 路径 (9, 8, 1, 1), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ420 : Fin 1 → Fin 3 → Trit
A₃₉ₗ420 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ420 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ420 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ420 fzero fzero = refl
orth₃₉ₗ420 fzero (fsuc fzero) = refl
orth₃₉ₗ420 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ420 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ420 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ420 = line-bound≡ B₃₉ A₃₉ₗ420 9 refl

--   叶 421: 路径 (9, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ421 : Fin 3 → Fin 1
s₃₉ₗ421 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 422: 路径 (9, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ422 : Fin 3 → Fin 1
s₃₉ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (9, 8, 2, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ423 : Fin 1 → Fin 3 → Trit
A₃₉ₗ423 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ423 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ423 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ423 fzero fzero = refl
orth₃₉ₗ423 fzero (fsuc fzero) = refl
orth₃₉ₗ423 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ423 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ423 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ423 = line-bound≡ B₃₉ A₃₉ₗ423 9 refl

--   叶 424: 路径 (9, 8, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ424 : Fin 1 → Fin 3 → Trit
A₃₉ₗ424 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ424 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ424 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ424 fzero fzero = refl
orth₃₉ₗ424 fzero (fsuc fzero) = refl
orth₃₉ₗ424 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ424 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ424 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ424 = line-bound≡ B₃₉ A₃₉ₗ424 9 refl

--   叶 425: 路径 (9, 8, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ425 : Fin 3 → Fin 1
s₃₉ₗ425 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 426: 路径 (9, 8, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ426 : Fin 3 → Fin 1
s₃₉ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 427: 路径 (9, 8, 3, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ427 : Fin 1 → Fin 3 → Trit
A₃₉ₗ427 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ427 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ427 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ427 fzero fzero = refl
orth₃₉ₗ427 fzero (fsuc fzero) = refl
orth₃₉ₗ427 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ427 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ427 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ427 = line-bound≡ B₃₉ A₃₉ₗ427 9 refl

--   叶 428: 路径 (9, 8, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ428 : Fin 3 → Fin 1
s₃₉ₗ428 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 429: 路径 (9, 8, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ429 : Fin 3 → Fin 1
s₃₉ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (9, 8, 3, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ430 : Fin 1 → Fin 3 → Trit
A₃₉ₗ430 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ430 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ430 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ430 fzero fzero = refl
orth₃₉ₗ430 fzero (fsuc fzero) = refl
orth₃₉ₗ430 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ430 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ430 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ430 = line-bound≡ B₃₉ A₃₉ₗ430 9 refl

--   叶 431: 路径 (9, 8, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ431 : Fin 1 → Fin 3 → Trit
A₃₉ₗ431 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ431 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ431 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ431 fzero fzero = refl
orth₃₉ₗ431 fzero (fsuc fzero) = refl
orth₃₉ₗ431 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ431 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ431 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ431 = line-bound≡ B₃₉ A₃₉ₗ431 9 refl

--   叶 432: 路径 (9, 8, 3, 3), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ432 : Fin 1 → Fin 3 → Trit
A₃₉ₗ432 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ432 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ432 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ432 fzero fzero = refl
orth₃₉ₗ432 fzero (fsuc fzero) = refl
orth₃₉ₗ432 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ432 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ432 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ432 = line-bound≡ B₃₉ A₃₉ₗ432 9 refl

--   叶 433: 路径 (9, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ433 : Fin 3 → Fin 1
s₃₉ₗ433 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 434: 路径 (9, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ434 : Fin 3 → Fin 1
s₃₉ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 435: 路径 (9, 8, 4, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ435 : Fin 1 → Fin 3 → Trit
A₃₉ₗ435 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ435 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ435 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ435 fzero fzero = refl
orth₃₉ₗ435 fzero (fsuc fzero) = refl
orth₃₉ₗ435 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ435 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ435 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ435 = line-bound≡ B₃₉ A₃₉ₗ435 9 refl

--   叶 436: 路径 (9, 8, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ436 : Fin 3 → Fin 1
s₃₉ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 437: 路径 (9, 8, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ437 : Fin 3 → Fin 1
s₃₉ₗ437 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 438: 路径 (9, 8, 4, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ438 : Fin 1 → Fin 3 → Trit
A₃₉ₗ438 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ438 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ438 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ438 fzero fzero = refl
orth₃₉ₗ438 fzero (fsuc fzero) = refl
orth₃₉ₗ438 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ438 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ438 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ438 = line-bound≡ B₃₉ A₃₉ₗ438 9 refl

--   叶 439: 路径 (9, 8, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ439 : Fin 1 → Fin 3 → Trit
A₃₉ₗ439 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ439 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ439 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ439 fzero fzero = refl
orth₃₉ₗ439 fzero (fsuc fzero) = refl
orth₃₉ₗ439 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ439 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ439 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ439 = line-bound≡ B₃₉ A₃₉ₗ439 9 refl

--   叶 440: 路径 (9, 8, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ440 : Fin 3 → Fin 1
s₃₉ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 441: 路径 (9, 8, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ441 : Fin 3 → Fin 1
s₃₉ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 442: 路径 (9, 8, 4, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ442 : Fin 1 → Fin 3 → Trit
A₃₉ₗ442 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ442 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ442 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ442 fzero fzero = refl
orth₃₉ₗ442 fzero (fsuc fzero) = refl
orth₃₉ₗ442 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ442 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ442 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ442 = line-bound≡ B₃₉ A₃₉ₗ442 9 refl

--   叶 443: 路径 (9, 8, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ443 : Fin 3 → Fin 1
s₃₉ₗ443 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 444: 路径 (9, 8, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ444 : Fin 3 → Fin 1
s₃₉ₗ444 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 445: 路径 (9, 8, 4, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ445 : Fin 1 → Fin 3 → Trit
A₃₉ₗ445 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ445 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ445 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ445 fzero fzero = refl
orth₃₉ₗ445 fzero (fsuc fzero) = refl
orth₃₉ₗ445 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ445 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ445 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ445 = line-bound≡ B₃₉ A₃₉ₗ445 9 refl

--   叶 446: 路径 (9, 8, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ446 : Fin 1 → Fin 3 → Trit
A₃₉ₗ446 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ446 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ446 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ446 fzero fzero = refl
orth₃₉ₗ446 fzero (fsuc fzero) = refl
orth₃₉ₗ446 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ446 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ446 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ446 = line-bound≡ B₃₉ A₃₉ₗ446 9 refl

--   叶 447: 路径 (9, 8, 4, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ447 : Fin 1 → Fin 3 → Trit
A₃₉ₗ447 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ447 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ447 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ447 fzero fzero = refl
orth₃₉ₗ447 fzero (fsuc fzero) = refl
orth₃₉ₗ447 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ447 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ447 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ447 = line-bound≡ B₃₉ A₃₉ₗ447 9 refl

--   叶 448: 路径 (9, 8, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ448 : Fin 3 → Fin 1
s₃₉ₗ448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 449: 路径 (9, 8, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ449 : Fin 3 → Fin 1
s₃₉ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (9, 8, 4, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ450 : Fin 1 → Fin 3 → Trit
A₃₉ₗ450 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ450 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ450 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ450 fzero fzero = refl
orth₃₉ₗ450 fzero (fsuc fzero) = refl
orth₃₉ₗ450 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ450 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ450 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ450 = line-bound≡ B₃₉ A₃₉ₗ450 9 refl

--   叶 451: 路径 (9, 8, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ451 : Fin 3 → Fin 1
s₃₉ₗ451 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 452: 路径 (9, 8, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ452 : Fin 3 → Fin 1
s₃₉ₗ452 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 453: 路径 (9, 8, 4, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ453 : Fin 1 → Fin 3 → Trit
A₃₉ₗ453 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ453 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ453 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ453 fzero fzero = refl
orth₃₉ₗ453 fzero (fsuc fzero) = refl
orth₃₉ₗ453 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ453 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ453 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ453 = line-bound≡ B₃₉ A₃₉ₗ453 9 refl

--   叶 454: 路径 (9, 8, 4, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ454 : Fin 1 → Fin 3 → Trit
A₃₉ₗ454 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ454 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ454 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ454 fzero fzero = refl
orth₃₉ₗ454 fzero (fsuc fzero) = refl
orth₃₉ₗ454 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ454 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ454 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ454 = line-bound≡ B₃₉ A₃₉ₗ454 9 refl

--   叶 455: 路径 (9, 8, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ455 : Fin 3 → Fin 1
s₃₉ₗ455 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 456: 路径 (9, 8, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ456 : Fin 3 → Fin 1
s₃₉ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 457: 路径 (9, 8, 4, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ457 : Fin 1 → Fin 3 → Trit
A₃₉ₗ457 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ457 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ457 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ457 fzero fzero = refl
orth₃₉ₗ457 fzero (fsuc fzero) = refl
orth₃₉ₗ457 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ457 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ457 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ457 = line-bound≡ B₃₉ A₃₉ₗ457 9 refl

--   叶 458: 路径 (9, 8, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ458 : Fin 3 → Fin 1
s₃₉ₗ458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 459: 路径 (9, 8, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ459 : Fin 3 → Fin 1
s₃₉ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 460: 路径 (9, 8, 4, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ460 : Fin 1 → Fin 3 → Trit
A₃₉ₗ460 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ460 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ460 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ460 fzero fzero = refl
orth₃₉ₗ460 fzero (fsuc fzero) = refl
orth₃₉ₗ460 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ460 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ460 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ460 = line-bound≡ B₃₉ A₃₉ₗ460 9 refl

--   叶 461: 路径 (9, 8, 4, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ461 : Fin 1 → Fin 3 → Trit
A₃₉ₗ461 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ461 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ461 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ461 fzero fzero = refl
orth₃₉ₗ461 fzero (fsuc fzero) = refl
orth₃₉ₗ461 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ461 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ461 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ461 = line-bound≡ B₃₉ A₃₉ₗ461 9 refl

--   叶 462: 路径 (9, 8, 4, 4, 3, 3), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ462 : Fin 1 → Fin 3 → Trit
A₃₉ₗ462 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ462 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ462 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ462 fzero fzero = refl
orth₃₉ₗ462 fzero (fsuc fzero) = refl
orth₃₉ₗ462 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ462 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ462 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ462 = line-bound≡ B₃₉ A₃₉ₗ462 9 refl

--   叶 463: 路径 (9, 8, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ463 : Fin 3 → Fin 1
s₃₉ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 464: 路径 (9, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ464 : Fin 1 → Fin 1
s₃₉ₗ464 = (λ { fzero → fzero })

--   叶 465: 路径 (9, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ465 : Fin 1 → Fin 1
s₃₉ₗ465 = (λ { fzero → fzero })

--   叶 466: 路径 (9, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ466 : Fin 3 → Fin 1
s₃₉ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 467: 路径 (9, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ467 : Fin 3 → Fin 1
s₃₉ₗ467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 468: 路径 (9, 8, 7, 1, 1), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ468 : Fin 1 → Fin 3 → Trit
A₃₉ₗ468 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ468 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ468 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ468 fzero fzero = refl
orth₃₉ₗ468 fzero (fsuc fzero) = refl
orth₃₉ₗ468 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ468 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ468 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ468 = line-bound≡ B₃₉ A₃₉ₗ468 9 refl

--   叶 469: 路径 (9, 8, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ469 : Fin 3 → Fin 1
s₃₉ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 470: 路径 (9, 8, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ470 : Fin 3 → Fin 1
s₃₉ₗ470 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 471: 路径 (9, 8, 7, 2, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ471 : Fin 1 → Fin 3 → Trit
A₃₉ₗ471 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ471 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ471 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ471 fzero fzero = refl
orth₃₉ₗ471 fzero (fsuc fzero) = refl
orth₃₉ₗ471 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ471 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ471 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ471 = line-bound≡ B₃₉ A₃₉ₗ471 9 refl

--   叶 472: 路径 (9, 8, 7, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ472 : Fin 1 → Fin 3 → Trit
A₃₉ₗ472 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ472 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ472 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ472 fzero fzero = refl
orth₃₉ₗ472 fzero (fsuc fzero) = refl
orth₃₉ₗ472 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ472 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ472 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ472 = line-bound≡ B₃₉ A₃₉ₗ472 9 refl

--   叶 473: 路径 (9, 8, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ473 : Fin 3 → Fin 1
s₃₉ₗ473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 474: 路径 (9, 8, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ474 : Fin 3 → Fin 1
s₃₉ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (9, 8, 7, 3, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ475 : Fin 1 → Fin 3 → Trit
A₃₉ₗ475 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ475 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ475 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ475 fzero fzero = refl
orth₃₉ₗ475 fzero (fsuc fzero) = refl
orth₃₉ₗ475 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ475 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ475 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ475 = line-bound≡ B₃₉ A₃₉ₗ475 9 refl

--   叶 476: 路径 (9, 8, 7, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ476 : Fin 3 → Fin 1
s₃₉ₗ476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 477: 路径 (9, 8, 7, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ477 : Fin 3 → Fin 1
s₃₉ₗ477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 478: 路径 (9, 8, 7, 3, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ478 : Fin 1 → Fin 3 → Trit
A₃₉ₗ478 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ478 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ478 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ478 fzero fzero = refl
orth₃₉ₗ478 fzero (fsuc fzero) = refl
orth₃₉ₗ478 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ478 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ478 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ478 = line-bound≡ B₃₉ A₃₉ₗ478 9 refl

--   叶 479: 路径 (9, 8, 7, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ479 : Fin 1 → Fin 3 → Trit
A₃₉ₗ479 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ479 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ479 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ479 fzero fzero = refl
orth₃₉ₗ479 fzero (fsuc fzero) = refl
orth₃₉ₗ479 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ479 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ479 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ479 = line-bound≡ B₃₉ A₃₉ₗ479 9 refl

--   叶 480: 路径 (9, 8, 7, 3, 3), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ480 : Fin 1 → Fin 3 → Trit
A₃₉ₗ480 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ480 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ480 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ480 fzero fzero = refl
orth₃₉ₗ480 fzero (fsuc fzero) = refl
orth₃₉ₗ480 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ480 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ480 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ480 = line-bound≡ B₃₉ A₃₉ₗ480 9 refl

--   叶 481: 路径 (9, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ481 : Fin 3 → Fin 1
s₃₉ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 482: 路径 (9, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ482 : Fin 3 → Fin 1
s₃₉ₗ482 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 483: 路径 (9, 8, 7, 4, 1, 1), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ483 : Fin 1 → Fin 3 → Trit
A₃₉ₗ483 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ483 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ483 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ483 fzero fzero = refl
orth₃₉ₗ483 fzero (fsuc fzero) = refl
orth₃₉ₗ483 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ483 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ483 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ483 = line-bound≡ B₃₉ A₃₉ₗ483 9 refl

--   叶 484: 路径 (9, 8, 7, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ484 : Fin 3 → Fin 1
s₃₉ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 485: 路径 (9, 8, 7, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ485 : Fin 3 → Fin 1
s₃₉ₗ485 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 486: 路径 (9, 8, 7, 4, 2, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ486 : Fin 1 → Fin 3 → Trit
A₃₉ₗ486 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ486 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ486 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ486 fzero fzero = refl
orth₃₉ₗ486 fzero (fsuc fzero) = refl
orth₃₉ₗ486 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ486 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ486 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ486 = line-bound≡ B₃₉ A₃₉ₗ486 9 refl

--   叶 487: 路径 (9, 8, 7, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ487 : Fin 1 → Fin 3 → Trit
A₃₉ₗ487 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ487 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ487 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ487 fzero fzero = refl
orth₃₉ₗ487 fzero (fsuc fzero) = refl
orth₃₉ₗ487 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ487 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ487 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ487 = line-bound≡ B₃₉ A₃₉ₗ487 9 refl

--   叶 488: 路径 (9, 8, 7, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ488 : Fin 3 → Fin 1
s₃₉ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 489: 路径 (9, 8, 7, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ489 : Fin 3 → Fin 1
s₃₉ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 490: 路径 (9, 8, 7, 4, 3, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ490 : Fin 1 → Fin 3 → Trit
A₃₉ₗ490 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ490 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ490 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ490 fzero fzero = refl
orth₃₉ₗ490 fzero (fsuc fzero) = refl
orth₃₉ₗ490 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ490 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ490 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ490 = line-bound≡ B₃₉ A₃₉ₗ490 9 refl

--   叶 491: 路径 (9, 8, 7, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ491 : Fin 3 → Fin 1
s₃₉ₗ491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 492: 路径 (9, 8, 7, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ492 : Fin 3 → Fin 1
s₃₉ₗ492 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 493: 路径 (9, 8, 7, 4, 3, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ493 : Fin 1 → Fin 3 → Trit
A₃₉ₗ493 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ493 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ493 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ493 fzero fzero = refl
orth₃₉ₗ493 fzero (fsuc fzero) = refl
orth₃₉ₗ493 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ493 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ493 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ493 = line-bound≡ B₃₉ A₃₉ₗ493 9 refl

--   叶 494: 路径 (9, 8, 7, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ494 : Fin 1 → Fin 3 → Trit
A₃₉ₗ494 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ494 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ494 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ494 fzero fzero = refl
orth₃₉ₗ494 fzero (fsuc fzero) = refl
orth₃₉ₗ494 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ494 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ494 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ494 = line-bound≡ B₃₉ A₃₉ₗ494 9 refl

--   叶 495: 路径 (9, 8, 7, 4, 3, 3), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ495 : Fin 1 → Fin 3 → Trit
A₃₉ₗ495 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ495 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ495 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ495 fzero fzero = refl
orth₃₉ₗ495 fzero (fsuc fzero) = refl
orth₃₉ₗ495 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ495 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ495 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ495 = line-bound≡ B₃₉ A₃₉ₗ495 9 refl

--   叶 496: 路径 (9, 8, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ496 : Fin 3 → Fin 1
s₃₉ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 497: 路径 (9, 8, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ497 : Fin 3 → Fin 1
s₃₉ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 498: 路径 (9, 8, 7, 4, 4, 1, 1), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ498 : Fin 1 → Fin 3 → Trit
A₃₉ₗ498 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ498 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ498 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ498 fzero fzero = refl
orth₃₉ₗ498 fzero (fsuc fzero) = refl
orth₃₉ₗ498 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ498 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ498 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ498 = line-bound≡ B₃₉ A₃₉ₗ498 9 refl

--   叶 499: 路径 (9, 8, 7, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ499 : Fin 3 → Fin 1
s₃₉ₗ499 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 500: 路径 (9, 8, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ500 : Fin 3 → Fin 1
s₃₉ₗ500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 501: 路径 (9, 8, 7, 4, 4, 2, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ501 : Fin 1 → Fin 3 → Trit
A₃₉ₗ501 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ501 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ501 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ501 fzero fzero = refl
orth₃₉ₗ501 fzero (fsuc fzero) = refl
orth₃₉ₗ501 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ501 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ501 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ501 = line-bound≡ B₃₉ A₃₉ₗ501 9 refl

--   叶 502: 路径 (9, 8, 7, 4, 4, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ502 : Fin 1 → Fin 3 → Trit
A₃₉ₗ502 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ502 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ502 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ502 fzero fzero = refl
orth₃₉ₗ502 fzero (fsuc fzero) = refl
orth₃₉ₗ502 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ502 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ502 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ502 = line-bound≡ B₃₉ A₃₉ₗ502 9 refl

--   叶 503: 路径 (9, 8, 7, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ503 : Fin 3 → Fin 1
s₃₉ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 504: 路径 (9, 8, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ504 : Fin 3 → Fin 1
s₃₉ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 505: 路径 (9, 8, 7, 4, 4, 3, 1, 1), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ505 : Fin 1 → Fin 3 → Trit
A₃₉ₗ505 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ505 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ505 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ505 fzero fzero = refl
orth₃₉ₗ505 fzero (fsuc fzero) = refl
orth₃₉ₗ505 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ505 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ505 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ505 = line-bound≡ B₃₉ A₃₉ₗ505 9 refl

--   叶 506: 路径 (9, 8, 7, 4, 4, 3, 2, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ506 : Fin 3 → Fin 1
s₃₉ₗ506 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 507: 路径 (9, 8, 7, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ507 : Fin 3 → Fin 1
s₃₉ₗ507 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 508: 路径 (9, 8, 7, 4, 4, 3, 2, 1, 1), 选格 [0, 7, 8], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ508 : Fin 1 → Fin 3 → Trit
A₃₉ₗ508 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ508 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ508 c k) ⊗ (ω₃₉ (path-nth (((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ508 fzero fzero = refl
orth₃₉ₗ508 fzero (fsuc fzero) = refl
orth₃₉ₗ508 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ508 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ508 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ508 = line-bound≡ B₃₉ A₃₉ₗ508 9 refl

--   叶 509: 路径 (9, 8, 7, 4, 4, 3, 2, 2), 选格 [0, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ509 : Fin 1 → Fin 3 → Trit
A₃₉ₗ509 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ509 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ509 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ509 fzero fzero = refl
orth₃₉ₗ509 fzero (fsuc fzero) = refl
orth₃₉ₗ509 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ509 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ509 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ509 = line-bound≡ B₃₉ A₃₉ₗ509 9 refl

--   叶 510: 路径 (9, 8, 7, 4, 4, 3, 3), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ510 : Fin 1 → Fin 3 → Trit
A₃₉ₗ510 fzero = vec₃ T₁ T₁ T₁
orth₃₉ₗ510 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ510 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ510 fzero fzero = refl
orth₃₉ₗ510 fzero (fsuc fzero) = refl
orth₃₉ₗ510 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ510 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ510 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ510 = line-bound≡ B₃₉ A₃₉ₗ510 9 refl

--   叶 511: 路径 (9, 8, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ511 : Fin 3 → Fin 1
s₃₉ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 512: 路径 (9, 8, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ512 : Fin 1 → Fin 1
s₃₉ₗ512 = (λ { fzero → fzero })

--   叶 513: 路径 (9, 8, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ513 : Fin 1 → Fin 1
s₃₉ₗ513 = (λ { fzero → fzero })

--   叶 514: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ514 : Fin 2 → Fin 1
s₃₉ₗ514 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 515: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ515 : Fin 2 → Fin 1
s₃₉ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 516: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ516 : Fin 2 → Fin 1
s₃₉ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₃₉k₀t₉ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
sub₃₉k₀t₉ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ514 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ513 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ512 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ510 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ510 9 hyp₃₉ₗ510 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ509 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ509 9 hyp₃₉ₗ509 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (leaf 1 3 A₃₉ₗ508 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ508 9 hyp₃₉ₗ508 ≤-refl
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ507 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ506 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ505 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ505 9 hyp₃₉ₗ505 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ502 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ502 9 hyp₃₉ₗ502 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ501 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ501 9 hyp₃₉ₗ501 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ499 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ498 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ498 9 hyp₃₉ₗ498 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ495 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ495 9 hyp₃₉ₗ495 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ494 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ494 9 hyp₃₉ₗ494 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ493 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ493 9 hyp₃₉ₗ493 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ492 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ490 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ490 9 hyp₃₉ₗ490 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ487 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ487 9 hyp₃₉ₗ487 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ486 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ486 9 hyp₃₉ₗ486 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ485 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ483 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ483 9 hyp₃₉ₗ483 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ482 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ480 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ480 9 hyp₃₉ₗ480 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ479 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ479 9 hyp₃₉ₗ479 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ478 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ478 9 hyp₃₉ₗ478 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ475 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ475 9 hyp₃₉ₗ475 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ472 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ472 9 hyp₃₉ₗ472 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ471 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ471 9 hyp₃₉ₗ471 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ470 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ468 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ468 9 hyp₃₉ₗ468 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ465 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ464 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ462 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ462 9 hyp₃₉ₗ462 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ461 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ461 9 hyp₃₉ₗ461 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ460 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ460 9 hyp₃₉ₗ460 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ457 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ457 9 hyp₃₉ₗ457 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ455 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ454 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ454 9 hyp₃₉ₗ454 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ453 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ453 9 hyp₃₉ₗ453 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ452 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ451 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ450 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ450 9 hyp₃₉ₗ450 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ447 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ447 9 hyp₃₉ₗ447 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ446 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ446 9 hyp₃₉ₗ446 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ445 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ445 9 hyp₃₉ₗ445 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ444 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ443 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ442 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ442 9 hyp₃₉ₗ442 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ439 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ439 9 hyp₃₉ₗ439 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ438 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ438 9 hyp₃₉ₗ438 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ437 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ435 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ435 9 hyp₃₉ₗ435 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ433 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ432 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ432 9 hyp₃₉ₗ432 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ431 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ431 9 hyp₃₉ₗ431 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ430 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ430 9 hyp₃₉ₗ430 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ428 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ427 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ427 9 hyp₃₉ₗ427 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ425 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ424 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ424 9 hyp₃₉ₗ424 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ423 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ423 9 hyp₃₉ₗ423 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ421 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ420 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ420 9 hyp₃₉ₗ420 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ419 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ418 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ417 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ416 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ415 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ413 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ413 9 hyp₃₉ₗ413 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ412 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ412 9 hyp₃₉ₗ412 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ411 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ411 9 hyp₃₉ₗ411 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ408 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ408 9 hyp₃₉ₗ408 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ405 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ405 9 hyp₃₉ₗ405 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ404 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ404 9 hyp₃₉ₗ404 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ403 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ401 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ401 9 hyp₃₉ₗ401 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ398 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ398 9 hyp₃₉ₗ398 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ397 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ397 9 hyp₃₉ₗ397 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ396 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ396 9 hyp₃₉ₗ396 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ394 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ393 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ393 9 hyp₃₉ₗ393 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ390 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ390 9 hyp₃₉ₗ390 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ389 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ389 9 hyp₃₉ₗ389 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ388 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ386 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ386 9 hyp₃₉ₗ386 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ383 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ383 9 hyp₃₉ₗ383 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ382 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ382 9 hyp₃₉ₗ382 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ381 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ381 9 hyp₃₉ₗ381 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ379 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ378 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ378 9 hyp₃₉ₗ378 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ375 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ375 9 hyp₃₉ₗ375 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ374 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ374 9 hyp₃₉ₗ374 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ371 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ371 9 hyp₃₉ₗ371 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ369 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ368 (λ { fzero → refl }) ≤-refl)
     , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ367 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ364 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ364 9 hyp₃₉ₗ364 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ363 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ363 9 hyp₃₉ₗ363 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ361 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ360 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ360 9 hyp₃₉ₗ360 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ357 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ357 9 hyp₃₉ₗ357 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ356 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ356 9 hyp₃₉ₗ356 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ354 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ353 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ353 9 hyp₃₉ₗ353 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ350 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ350 9 hyp₃₉ₗ350 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ349 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ349 9 hyp₃₉ₗ349 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ348 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ347 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ346 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ346 9 hyp₃₉ₗ346 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ342 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ342 9 hyp₃₉ₗ342 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ341 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ341 9 hyp₃₉ₗ341 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ338 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ338 9 hyp₃₉ₗ338 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ337 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ336 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ335 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ335 9 hyp₃₉ₗ335 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ334 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ334 9 hyp₃₉ₗ334 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ331 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ331 9 hyp₃₉ₗ331 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ328 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ328 9 hyp₃₉ₗ328 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ327 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ327 9 hyp₃₉ₗ327 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ324 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ324 9 hyp₃₉ₗ324 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ3 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ320 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ320 9 hyp₃₉ₗ320 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ319 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ319 9 hyp₃₉ₗ319 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ316 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ316 9 hyp₃₉ₗ316 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ313 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ313 9 hyp₃₉ₗ313 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ312 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ312 9 hyp₃₉ₗ312 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ309 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ309 9 hyp₃₉ₗ309 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ306 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ306 9 hyp₃₉ₗ306 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ305 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ305 9 hyp₃₉ₗ305 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ302 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ302 9 hyp₃₉ₗ302 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 10: 路径 (10), 274 片叶子
--   叶 517: 路径 (10, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ517 : Fin 3 → Fin 1
s₃₉ₗ517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 518: 路径 (10, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ518 : Fin 3 → Fin 1
s₃₉ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 519: 路径 (10, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ519 : Fin 3 → Fin 1
s₃₉ₗ519 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 520: 路径 (10, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ520 : Fin 3 → Fin 1
s₃₉ₗ520 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 521: 路径 (10, 2, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ521 : Fin 3 → Fin 1
s₃₉ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 522: 路径 (10, 2, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ522 : Fin 3 → Fin 1
s₃₉ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 523: 路径 (10, 2, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ523 : Fin 3 → Fin 1
s₃₉ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 524: 路径 (10, 2, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ524 : Fin 3 → Fin 1
s₃₉ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 525: 路径 (10, 2, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ525 : Fin 1 → Fin 3 → Trit
A₃₉ₗ525 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ525 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ525 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ525 fzero fzero = refl
orth₃₉ₗ525 fzero (fsuc fzero) = refl
orth₃₉ₗ525 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ525 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ525 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ525 = line-bound≡ B₃₉ A₃₉ₗ525 9 refl

--   叶 526: 路径 (10, 3, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ526 : Fin 3 → Fin 1
s₃₉ₗ526 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 527: 路径 (10, 3, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ527 : Fin 3 → Fin 1
s₃₉ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 528: 路径 (10, 3, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ528 : Fin 3 → Fin 1
s₃₉ₗ528 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 529: 路径 (10, 3, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ529 : Fin 3 → Fin 1
s₃₉ₗ529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 530: 路径 (10, 3, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ530 : Fin 3 → Fin 1
s₃₉ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 531: 路径 (10, 3, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ531 : Fin 3 → Fin 1
s₃₉ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 532: 路径 (10, 3, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ532 : Fin 3 → Fin 1
s₃₉ₗ532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 533: 路径 (10, 3, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ533 : Fin 3 → Fin 1
s₃₉ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 534: 路径 (10, 3, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ534 : Fin 1 → Fin 3 → Trit
A₃₉ₗ534 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ534 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ534 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ534 fzero fzero = refl
orth₃₉ₗ534 fzero (fsuc fzero) = refl
orth₃₉ₗ534 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ534 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ534 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ534 = line-bound≡ B₃₉ A₃₉ₗ534 9 refl

--   叶 535: 路径 (10, 3, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ535 : Fin 1 → Fin 3 → Trit
A₃₉ₗ535 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ535 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ535 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ535 fzero fzero = refl
orth₃₉ₗ535 fzero (fsuc fzero) = refl
orth₃₉ₗ535 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ535 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ535 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ535 = line-bound≡ B₃₉ A₃₉ₗ535 9 refl

--   叶 536: 路径 (10, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ536 : Fin 3 → Fin 1
s₃₉ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 537: 路径 (10, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ537 : Fin 3 → Fin 1
s₃₉ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 538: 路径 (10, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ538 : Fin 3 → Fin 1
s₃₉ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 539: 路径 (10, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ539 : Fin 3 → Fin 1
s₃₉ₗ539 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 540: 路径 (10, 4, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ540 : Fin 3 → Fin 1
s₃₉ₗ540 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 541: 路径 (10, 4, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ541 : Fin 3 → Fin 1
s₃₉ₗ541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 542: 路径 (10, 4, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ542 : Fin 3 → Fin 1
s₃₉ₗ542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 543: 路径 (10, 4, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ543 : Fin 3 → Fin 1
s₃₉ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 544: 路径 (10, 4, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ544 : Fin 1 → Fin 3 → Trit
A₃₉ₗ544 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ544 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ544 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ544 fzero fzero = refl
orth₃₉ₗ544 fzero (fsuc fzero) = refl
orth₃₉ₗ544 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ544 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ544 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ544 = line-bound≡ B₃₉ A₃₉ₗ544 9 refl

--   叶 545: 路径 (10, 4, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ545 : Fin 3 → Fin 1
s₃₉ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 546: 路径 (10, 4, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ546 : Fin 3 → Fin 1
s₃₉ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 547: 路径 (10, 4, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ547 : Fin 3 → Fin 1
s₃₉ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 548: 路径 (10, 4, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ548 : Fin 3 → Fin 1
s₃₉ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 549: 路径 (10, 4, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ549 : Fin 3 → Fin 1
s₃₉ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 550: 路径 (10, 4, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ550 : Fin 3 → Fin 1
s₃₉ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 551: 路径 (10, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ551 : Fin 3 → Fin 1
s₃₉ₗ551 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 552: 路径 (10, 4, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ552 : Fin 3 → Fin 1
s₃₉ₗ552 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 553: 路径 (10, 4, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ553 : Fin 1 → Fin 3 → Trit
A₃₉ₗ553 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ553 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ553 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ553 fzero fzero = refl
orth₃₉ₗ553 fzero (fsuc fzero) = refl
orth₃₉ₗ553 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ553 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ553 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ553 = line-bound≡ B₃₉ A₃₉ₗ553 9 refl

--   叶 554: 路径 (10, 4, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ554 : Fin 1 → Fin 3 → Trit
A₃₉ₗ554 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ554 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ554 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ554 fzero fzero = refl
orth₃₉ₗ554 fzero (fsuc fzero) = refl
orth₃₉ₗ554 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ554 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ554 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ554 = line-bound≡ B₃₉ A₃₉ₗ554 9 refl

--   叶 555: 路径 (10, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ555 : Fin 3 → Fin 1
s₃₉ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 556: 路径 (10, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ556 : Fin 3 → Fin 1
s₃₉ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 557: 路径 (10, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ557 : Fin 3 → Fin 1
s₃₉ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 558: 路径 (10, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ558 : Fin 3 → Fin 1
s₃₉ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 559: 路径 (10, 4, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ559 : Fin 3 → Fin 1
s₃₉ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 560: 路径 (10, 4, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ560 : Fin 3 → Fin 1
s₃₉ₗ560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 561: 路径 (10, 4, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ561 : Fin 3 → Fin 1
s₃₉ₗ561 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 562: 路径 (10, 4, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ562 : Fin 3 → Fin 1
s₃₉ₗ562 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 563: 路径 (10, 4, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ563 : Fin 1 → Fin 3 → Trit
A₃₉ₗ563 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ563 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ563 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ563 fzero fzero = refl
orth₃₉ₗ563 fzero (fsuc fzero) = refl
orth₃₉ₗ563 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ563 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ563 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ563 = line-bound≡ B₃₉ A₃₉ₗ563 9 refl

--   叶 564: 路径 (10, 4, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ564 : Fin 3 → Fin 1
s₃₉ₗ564 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 565: 路径 (10, 4, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ565 : Fin 3 → Fin 1
s₃₉ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 566: 路径 (10, 4, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ566 : Fin 3 → Fin 1
s₃₉ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 567: 路径 (10, 4, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ567 : Fin 3 → Fin 1
s₃₉ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 568: 路径 (10, 4, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ568 : Fin 3 → Fin 1
s₃₉ₗ568 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 569: 路径 (10, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ569 : Fin 3 → Fin 1
s₃₉ₗ569 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 570: 路径 (10, 4, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ570 : Fin 3 → Fin 1
s₃₉ₗ570 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 571: 路径 (10, 4, 4, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ571 : Fin 3 → Fin 1
s₃₉ₗ571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 572: 路径 (10, 4, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ572 : Fin 1 → Fin 3 → Trit
A₃₉ₗ572 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ572 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ572 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ572 fzero fzero = refl
orth₃₉ₗ572 fzero (fsuc fzero) = refl
orth₃₉ₗ572 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ572 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ572 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ572 = line-bound≡ B₃₉ A₃₉ₗ572 9 refl

--   叶 573: 路径 (10, 4, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ573 : Fin 1 → Fin 3 → Trit
A₃₉ₗ573 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ573 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ573 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ573 fzero fzero = refl
orth₃₉ₗ573 fzero (fsuc fzero) = refl
orth₃₉ₗ573 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ573 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ573 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ573 = line-bound≡ B₃₉ A₃₉ₗ573 9 refl

--   叶 574: 路径 (10, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ574 : Fin 3 → Fin 1
s₃₉ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 575: 路径 (10, 5), 选格 [1], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ575 : Fin 1 → Fin 1
s₃₉ₗ575 = (λ { fzero → fzero })

--   叶 576: 路径 (10, 6), 选格 [1], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ576 : Fin 1 → Fin 1
s₃₉ₗ576 = (λ { fzero → fzero })

--   叶 577: 路径 (10, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ577 : Fin 3 → Fin 1
s₃₉ₗ577 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 578: 路径 (10, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ578 : Fin 3 → Fin 1
s₃₉ₗ578 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 579: 路径 (10, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ579 : Fin 3 → Fin 1
s₃₉ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 580: 路径 (10, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ580 : Fin 3 → Fin 1
s₃₉ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 581: 路径 (10, 7, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ581 : Fin 3 → Fin 1
s₃₉ₗ581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 582: 路径 (10, 7, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ582 : Fin 3 → Fin 1
s₃₉ₗ582 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 583: 路径 (10, 7, 2, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ583 : Fin 3 → Fin 1
s₃₉ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 584: 路径 (10, 7, 2, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ584 : Fin 3 → Fin 1
s₃₉ₗ584 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 585: 路径 (10, 7, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ585 : Fin 1 → Fin 3 → Trit
A₃₉ₗ585 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ585 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ585 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ585 fzero fzero = refl
orth₃₉ₗ585 fzero (fsuc fzero) = refl
orth₃₉ₗ585 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ585 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ585 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ585 = line-bound≡ B₃₉ A₃₉ₗ585 9 refl

--   叶 586: 路径 (10, 7, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ586 : Fin 3 → Fin 1
s₃₉ₗ586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 587: 路径 (10, 7, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ587 : Fin 3 → Fin 1
s₃₉ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 588: 路径 (10, 7, 3, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ588 : Fin 3 → Fin 1
s₃₉ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 589: 路径 (10, 7, 3, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ589 : Fin 3 → Fin 1
s₃₉ₗ589 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 590: 路径 (10, 7, 3, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ590 : Fin 3 → Fin 1
s₃₉ₗ590 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 591: 路径 (10, 7, 3, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ591 : Fin 3 → Fin 1
s₃₉ₗ591 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 592: 路径 (10, 7, 3, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ592 : Fin 3 → Fin 1
s₃₉ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 593: 路径 (10, 7, 3, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ593 : Fin 3 → Fin 1
s₃₉ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 594: 路径 (10, 7, 3, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ594 : Fin 1 → Fin 3 → Trit
A₃₉ₗ594 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ594 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ594 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ594 fzero fzero = refl
orth₃₉ₗ594 fzero (fsuc fzero) = refl
orth₃₉ₗ594 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ594 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ594 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ594 = line-bound≡ B₃₉ A₃₉ₗ594 9 refl

--   叶 595: 路径 (10, 7, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ595 : Fin 1 → Fin 3 → Trit
A₃₉ₗ595 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ595 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ595 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ595 fzero fzero = refl
orth₃₉ₗ595 fzero (fsuc fzero) = refl
orth₃₉ₗ595 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ595 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ595 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ595 = line-bound≡ B₃₉ A₃₉ₗ595 9 refl

--   叶 596: 路径 (10, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ596 : Fin 3 → Fin 1
s₃₉ₗ596 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 597: 路径 (10, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ597 : Fin 3 → Fin 1
s₃₉ₗ597 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 598: 路径 (10, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ598 : Fin 3 → Fin 1
s₃₉ₗ598 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 599: 路径 (10, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ599 : Fin 3 → Fin 1
s₃₉ₗ599 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 600: 路径 (10, 7, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ600 : Fin 3 → Fin 1
s₃₉ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 601: 路径 (10, 7, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ601 : Fin 3 → Fin 1
s₃₉ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 602: 路径 (10, 7, 4, 2, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ602 : Fin 3 → Fin 1
s₃₉ₗ602 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 603: 路径 (10, 7, 4, 2, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ603 : Fin 3 → Fin 1
s₃₉ₗ603 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 604: 路径 (10, 7, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ604 : Fin 1 → Fin 3 → Trit
A₃₉ₗ604 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ604 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ604 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ604 fzero fzero = refl
orth₃₉ₗ604 fzero (fsuc fzero) = refl
orth₃₉ₗ604 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ604 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ604 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ604 = line-bound≡ B₃₉ A₃₉ₗ604 9 refl

--   叶 605: 路径 (10, 7, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ605 : Fin 3 → Fin 1
s₃₉ₗ605 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 606: 路径 (10, 7, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ606 : Fin 3 → Fin 1
s₃₉ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (10, 7, 4, 3, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ607 : Fin 3 → Fin 1
s₃₉ₗ607 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 608: 路径 (10, 7, 4, 3, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ608 : Fin 3 → Fin 1
s₃₉ₗ608 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 609: 路径 (10, 7, 4, 3, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ609 : Fin 3 → Fin 1
s₃₉ₗ609 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 610: 路径 (10, 7, 4, 3, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ610 : Fin 3 → Fin 1
s₃₉ₗ610 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 611: 路径 (10, 7, 4, 3, 2, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ611 : Fin 3 → Fin 1
s₃₉ₗ611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 612: 路径 (10, 7, 4, 3, 2, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ612 : Fin 3 → Fin 1
s₃₉ₗ612 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 613: 路径 (10, 7, 4, 3, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ613 : Fin 1 → Fin 3 → Trit
A₃₉ₗ613 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ613 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ613 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ613 fzero fzero = refl
orth₃₉ₗ613 fzero (fsuc fzero) = refl
orth₃₉ₗ613 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ613 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ613 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ613 = line-bound≡ B₃₉ A₃₉ₗ613 9 refl

--   叶 614: 路径 (10, 7, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ614 : Fin 1 → Fin 3 → Trit
A₃₉ₗ614 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ614 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ614 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ614 fzero fzero = refl
orth₃₉ₗ614 fzero (fsuc fzero) = refl
orth₃₉ₗ614 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ614 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ614 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ614 = line-bound≡ B₃₉ A₃₉ₗ614 9 refl

--   叶 615: 路径 (10, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ615 : Fin 3 → Fin 1
s₃₉ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 616: 路径 (10, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ616 : Fin 3 → Fin 1
s₃₉ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 617: 路径 (10, 7, 4, 4, 1, 1), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₃₉ₗ617 : Fin 1 → Fin 3 → Trit
A₃₉ₗ617 fzero = vec₃ T₁ T₀ T₀
M₃₉ₗ617 : Fin 6 → Fin 6
M₃₉ₗ617 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₃₉ₗ617 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₉ₗ617 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₃₉ₗ617 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₃₉ₗ617 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₃₉ₗ617 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₃₉ₗ617 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₃₉ₗ617 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₃₉ₗ617 q)) k)) ≡ T₀
orth₃₉ₗ617 fzero fzero = refl
orth₃₉ₗ617 fzero (fsuc fzero) = refl
orth₃₉ₗ617 fzero (fsuc (fsuc fzero)) = refl
orth₃₉ₗ617 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₃₉ₗ617 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₃₉ₗ617 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₃₉ₗ617-inj : ∀ q q′ → M₃₉ₗ617 q ≡ M₃₉ₗ617 q′ → q ≡ q′
M₃₉ₗ617-inj fzero fzero refl = refl
M₃₉ₗ617-inj fzero (fsuc fzero) ()
M₃₉ₗ617-inj fzero (fsuc (fsuc fzero)) ()
M₃₉ₗ617-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ617-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ617-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ617-inj (fsuc fzero) fzero ()
M₃₉ₗ617-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₉ₗ617-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₉ₗ617-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ617-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ617-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ617-inj (fsuc (fsuc fzero)) fzero ()
M₃₉ₗ617-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₉ₗ617-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₉ₗ617-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ617-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ617-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₉ₗ617-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ617-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₃₉ₗ617 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ617 c k) ⊗ (T₃₉ k y z))) r → 6 ≤ r
hyp₃₉ₗ617 = line-bound≡ B₃₉ A₃₉ₗ617 6 refl

--   叶 618: 路径 (10, 7, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ618 : Fin 3 → Fin 1
s₃₉ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 619: 路径 (10, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ619 : Fin 3 → Fin 1
s₃₉ₗ619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 620: 路径 (10, 7, 4, 4, 2, 1, 1), 选格 [0, 1, 2, 3, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₃₉ₗ620 : Fin 1 → Fin 3 → Trit
A₃₉ₗ620 fzero = vec₃ T₁ T₀ T₀
M₃₉ₗ620 : Fin 6 → Fin 7
M₃₉ₗ620 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₃₉ₗ620 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₃₉ₗ620 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₉ₗ620 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₃₉ₗ620 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₃₉ₗ620 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₃₉ₗ620 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₃₉ₗ620 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₃₉ₗ620 q)) k)) ≡ T₀
orth₃₉ₗ620 fzero fzero = refl
orth₃₉ₗ620 fzero (fsuc fzero) = refl
orth₃₉ₗ620 fzero (fsuc (fsuc fzero)) = refl
orth₃₉ₗ620 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₃₉ₗ620 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₃₉ₗ620 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₃₉ₗ620-inj : ∀ q q′ → M₃₉ₗ620 q ≡ M₃₉ₗ620 q′ → q ≡ q′
M₃₉ₗ620-inj fzero fzero refl = refl
M₃₉ₗ620-inj fzero (fsuc fzero) ()
M₃₉ₗ620-inj fzero (fsuc (fsuc fzero)) ()
M₃₉ₗ620-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ620-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ620-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ620-inj (fsuc fzero) fzero ()
M₃₉ₗ620-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₉ₗ620-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₉ₗ620-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ620-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ620-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ620-inj (fsuc (fsuc fzero)) fzero ()
M₃₉ₗ620-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₉ₗ620-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₉ₗ620-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ620-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ620-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₉ₗ620-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ620-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₃₉ₗ620 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ620 c k) ⊗ (T₃₉ k y z))) r → 6 ≤ r
hyp₃₉ₗ620 = line-bound≡ B₃₉ A₃₉ₗ620 6 refl

--   叶 621: 路径 (10, 7, 4, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ621 : Fin 1 → Fin 3 → Trit
A₃₉ₗ621 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ621 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ621 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ621 fzero fzero = refl
orth₃₉ₗ621 fzero (fsuc fzero) = refl
orth₃₉ₗ621 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ621 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ621 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ621 = line-bound≡ B₃₉ A₃₉ₗ621 9 refl

--   叶 622: 路径 (10, 7, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ622 : Fin 3 → Fin 1
s₃₉ₗ622 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 623: 路径 (10, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ623 : Fin 3 → Fin 1
s₃₉ₗ623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 624: 路径 (10, 7, 4, 4, 3, 1, 1), 选格 [0, 1, 2, 3, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₃₉ₗ624 : Fin 1 → Fin 3 → Trit
A₃₉ₗ624 fzero = vec₃ T₁ T₀ T₀
M₃₉ₗ624 : Fin 6 → Fin 7
M₃₉ₗ624 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₃₉ₗ624 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₃₉ₗ624 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₉ₗ624 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
M₃₉ₗ624 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₃₉ₗ624 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₃₉ₗ624 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₃₉ₗ624 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₃₉ₗ624 q)) k)) ≡ T₀
orth₃₉ₗ624 fzero fzero = refl
orth₃₉ₗ624 fzero (fsuc fzero) = refl
orth₃₉ₗ624 fzero (fsuc (fsuc fzero)) = refl
orth₃₉ₗ624 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₃₉ₗ624 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₃₉ₗ624 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₃₉ₗ624-inj : ∀ q q′ → M₃₉ₗ624 q ≡ M₃₉ₗ624 q′ → q ≡ q′
M₃₉ₗ624-inj fzero fzero refl = refl
M₃₉ₗ624-inj fzero (fsuc fzero) ()
M₃₉ₗ624-inj fzero (fsuc (fsuc fzero)) ()
M₃₉ₗ624-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ624-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ624-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ624-inj (fsuc fzero) fzero ()
M₃₉ₗ624-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₉ₗ624-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₉ₗ624-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ624-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ624-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ624-inj (fsuc (fsuc fzero)) fzero ()
M₃₉ₗ624-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₉ₗ624-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₉ₗ624-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ624-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ624-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₉ₗ624-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ624-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₃₉ₗ624 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ624 c k) ⊗ (T₃₉ k y z))) r → 6 ≤ r
hyp₃₉ₗ624 = line-bound≡ B₃₉ A₃₉ₗ624 6 refl

--   叶 625: 路径 (10, 7, 4, 4, 3, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ625 : Fin 3 → Fin 1
s₃₉ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 626: 路径 (10, 7, 4, 4, 3, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ626 : Fin 3 → Fin 1
s₃₉ₗ626 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 627: 路径 (10, 7, 4, 4, 3, 2, 1, 1), 选格 [0, 1, 2, 3, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₃₉ₗ627 : Fin 1 → Fin 3 → Trit
A₃₉ₗ627 fzero = vec₃ T₁ T₀ T₀
M₃₉ₗ627 : Fin 6 → Fin 8
M₃₉ₗ627 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
M₃₉ₗ627 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₃₉ₗ627 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₃₉ₗ627 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₃₉ₗ627 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₃₉ₗ627 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₃₉ₗ627 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₃₉ₗ627 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₃₉ₗ627 q)) k)) ≡ T₀
orth₃₉ₗ627 fzero fzero = refl
orth₃₉ₗ627 fzero (fsuc fzero) = refl
orth₃₉ₗ627 fzero (fsuc (fsuc fzero)) = refl
orth₃₉ₗ627 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₃₉ₗ627 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₃₉ₗ627 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₃₉ₗ627-inj : ∀ q q′ → M₃₉ₗ627 q ≡ M₃₉ₗ627 q′ → q ≡ q′
M₃₉ₗ627-inj fzero fzero refl = refl
M₃₉ₗ627-inj fzero (fsuc fzero) ()
M₃₉ₗ627-inj fzero (fsuc (fsuc fzero)) ()
M₃₉ₗ627-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ627-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ627-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ627-inj (fsuc fzero) fzero ()
M₃₉ₗ627-inj (fsuc fzero) (fsuc fzero) refl = refl
M₃₉ₗ627-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₃₉ₗ627-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ627-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ627-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ627-inj (fsuc (fsuc fzero)) fzero ()
M₃₉ₗ627-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₃₉ₗ627-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₃₉ₗ627-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ627-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ627-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₃₉ₗ627-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₃₉ₗ627-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₃₉ₗ627 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ627 c k) ⊗ (T₃₉ k y z))) r → 6 ≤ r
hyp₃₉ₗ627 = line-bound≡ B₃₉ A₃₉ₗ627 6 refl

--   叶 628: 路径 (10, 7, 4, 4, 3, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ628 : Fin 1 → Fin 3 → Trit
A₃₉ₗ628 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ628 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ628 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ628 fzero fzero = refl
orth₃₉ₗ628 fzero (fsuc fzero) = refl
orth₃₉ₗ628 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ628 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ628 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ628 = line-bound≡ B₃₉ A₃₉ₗ628 9 refl

--   叶 629: 路径 (10, 7, 4, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ629 : Fin 1 → Fin 3 → Trit
A₃₉ₗ629 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ629 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ629 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ629 fzero fzero = refl
orth₃₉ₗ629 fzero (fsuc fzero) = refl
orth₃₉ₗ629 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ629 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ629 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ629 = line-bound≡ B₃₉ A₃₉ₗ629 9 refl

--   叶 630: 路径 (10, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ630 : Fin 3 → Fin 1
s₃₉ₗ630 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 631: 路径 (10, 7, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ631 : Fin 1 → Fin 1
s₃₉ₗ631 = (λ { fzero → fzero })

--   叶 632: 路径 (10, 7, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ632 : Fin 1 → Fin 1
s₃₉ₗ632 = (λ { fzero → fzero })

--   叶 633: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ633 : Fin 2 → Fin 1
s₃₉ₗ633 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 634: 路径 (10, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ634 : Fin 3 → Fin 1
s₃₉ₗ634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 635: 路径 (10, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ635 : Fin 3 → Fin 1
s₃₉ₗ635 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 636: 路径 (10, 8, 1, 1), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ636 : Fin 1 → Fin 3 → Trit
A₃₉ₗ636 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ636 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ636 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ636 fzero fzero = refl
orth₃₉ₗ636 fzero (fsuc fzero) = refl
orth₃₉ₗ636 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ636 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ636 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ636 = line-bound≡ B₃₉ A₃₉ₗ636 9 refl

--   叶 637: 路径 (10, 8, 2, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ637 : Fin 3 → Fin 1
s₃₉ₗ637 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 638: 路径 (10, 8, 2, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ638 : Fin 3 → Fin 1
s₃₉ₗ638 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 639: 路径 (10, 8, 2, 1, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ639 : Fin 1 → Fin 3 → Trit
A₃₉ₗ639 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ639 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ639 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ639 fzero fzero = refl
orth₃₉ₗ639 fzero (fsuc fzero) = refl
orth₃₉ₗ639 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ639 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ639 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ639 = line-bound≡ B₃₉ A₃₉ₗ639 9 refl

--   叶 640: 路径 (10, 8, 2, 2), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ640 : Fin 1 → Fin 3 → Trit
A₃₉ₗ640 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ640 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ640 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ640 fzero fzero = refl
orth₃₉ₗ640 fzero (fsuc fzero) = refl
orth₃₉ₗ640 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ640 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ640 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ640 = line-bound≡ B₃₉ A₃₉ₗ640 9 refl

--   叶 641: 路径 (10, 8, 3), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ641 : Fin 1 → Fin 3 → Trit
A₃₉ₗ641 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ641 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ641 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ641 fzero fzero = refl
orth₃₉ₗ641 fzero (fsuc fzero) = refl
orth₃₉ₗ641 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ641 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ641 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ641 = line-bound≡ B₃₉ A₃₉ₗ641 9 refl

--   叶 642: 路径 (10, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ642 : Fin 3 → Fin 1
s₃₉ₗ642 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 643: 路径 (10, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ643 : Fin 3 → Fin 1
s₃₉ₗ643 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 644: 路径 (10, 8, 4, 1, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ644 : Fin 1 → Fin 3 → Trit
A₃₉ₗ644 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ644 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ644 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ644 fzero fzero = refl
orth₃₉ₗ644 fzero (fsuc fzero) = refl
orth₃₉ₗ644 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ644 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ644 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ644 = line-bound≡ B₃₉ A₃₉ₗ644 9 refl

--   叶 645: 路径 (10, 8, 4, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ645 : Fin 3 → Fin 1
s₃₉ₗ645 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 646: 路径 (10, 8, 4, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ646 : Fin 3 → Fin 1
s₃₉ₗ646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 647: 路径 (10, 8, 4, 2, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ647 : Fin 1 → Fin 3 → Trit
A₃₉ₗ647 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ647 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ647 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ647 fzero fzero = refl
orth₃₉ₗ647 fzero (fsuc fzero) = refl
orth₃₉ₗ647 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ647 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ647 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ647 = line-bound≡ B₃₉ A₃₉ₗ647 9 refl

--   叶 648: 路径 (10, 8, 4, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ648 : Fin 1 → Fin 3 → Trit
A₃₉ₗ648 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ648 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ648 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ648 fzero fzero = refl
orth₃₉ₗ648 fzero (fsuc fzero) = refl
orth₃₉ₗ648 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ648 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ648 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ648 = line-bound≡ B₃₉ A₃₉ₗ648 9 refl

--   叶 649: 路径 (10, 8, 4, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ649 : Fin 1 → Fin 3 → Trit
A₃₉ₗ649 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ649 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ649 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ649 fzero fzero = refl
orth₃₉ₗ649 fzero (fsuc fzero) = refl
orth₃₉ₗ649 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ649 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ649 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ649 = line-bound≡ B₃₉ A₃₉ₗ649 9 refl

--   叶 650: 路径 (10, 8, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ650 : Fin 3 → Fin 1
s₃₉ₗ650 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 651: 路径 (10, 8, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ651 : Fin 3 → Fin 1
s₃₉ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 652: 路径 (10, 8, 4, 4, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ652 : Fin 1 → Fin 3 → Trit
A₃₉ₗ652 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ652 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ652 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ652 fzero fzero = refl
orth₃₉ₗ652 fzero (fsuc fzero) = refl
orth₃₉ₗ652 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ652 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ652 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ652 = line-bound≡ B₃₉ A₃₉ₗ652 9 refl

--   叶 653: 路径 (10, 8, 4, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ653 : Fin 3 → Fin 1
s₃₉ₗ653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 654: 路径 (10, 8, 4, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ654 : Fin 3 → Fin 1
s₃₉ₗ654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 655: 路径 (10, 8, 4, 4, 2, 1, 1), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ655 : Fin 1 → Fin 3 → Trit
A₃₉ₗ655 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ655 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ655 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ655 fzero fzero = refl
orth₃₉ₗ655 fzero (fsuc fzero) = refl
orth₃₉ₗ655 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ655 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ655 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ655 = line-bound≡ B₃₉ A₃₉ₗ655 9 refl

--   叶 656: 路径 (10, 8, 4, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ656 : Fin 1 → Fin 3 → Trit
A₃₉ₗ656 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ656 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ656 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ656 fzero fzero = refl
orth₃₉ₗ656 fzero (fsuc fzero) = refl
orth₃₉ₗ656 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ656 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ656 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ656 = line-bound≡ B₃₉ A₃₉ₗ656 9 refl

--   叶 657: 路径 (10, 8, 4, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ657 : Fin 1 → Fin 3 → Trit
A₃₉ₗ657 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ657 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ657 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ657 fzero fzero = refl
orth₃₉ₗ657 fzero (fsuc fzero) = refl
orth₃₉ₗ657 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ657 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ657 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ657 = line-bound≡ B₃₉ A₃₉ₗ657 9 refl

--   叶 658: 路径 (10, 8, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ658 : Fin 3 → Fin 1
s₃₉ₗ658 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 659: 路径 (10, 8, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ659 : Fin 1 → Fin 1
s₃₉ₗ659 = (λ { fzero → fzero })

--   叶 660: 路径 (10, 8, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ660 : Fin 1 → Fin 1
s₃₉ₗ660 = (λ { fzero → fzero })

--   叶 661: 路径 (10, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ661 : Fin 3 → Fin 1
s₃₉ₗ661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 662: 路径 (10, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ662 : Fin 3 → Fin 1
s₃₉ₗ662 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 663: 路径 (10, 8, 7, 1, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ663 : Fin 1 → Fin 3 → Trit
A₃₉ₗ663 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ663 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ663 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ663 fzero fzero = refl
orth₃₉ₗ663 fzero (fsuc fzero) = refl
orth₃₉ₗ663 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ663 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ663 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ663 = line-bound≡ B₃₉ A₃₉ₗ663 9 refl

--   叶 664: 路径 (10, 8, 7, 2, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ664 : Fin 3 → Fin 1
s₃₉ₗ664 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 665: 路径 (10, 8, 7, 2, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ665 : Fin 3 → Fin 1
s₃₉ₗ665 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 666: 路径 (10, 8, 7, 2, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ666 : Fin 1 → Fin 3 → Trit
A₃₉ₗ666 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ666 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ666 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ666 fzero fzero = refl
orth₃₉ₗ666 fzero (fsuc fzero) = refl
orth₃₉ₗ666 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ666 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ666 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ666 = line-bound≡ B₃₉ A₃₉ₗ666 9 refl

--   叶 667: 路径 (10, 8, 7, 2, 2), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ667 : Fin 1 → Fin 3 → Trit
A₃₉ₗ667 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ667 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ667 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ667 fzero fzero = refl
orth₃₉ₗ667 fzero (fsuc fzero) = refl
orth₃₉ₗ667 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ667 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ667 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ667 = line-bound≡ B₃₉ A₃₉ₗ667 9 refl

--   叶 668: 路径 (10, 8, 7, 3), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ668 : Fin 1 → Fin 3 → Trit
A₃₉ₗ668 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ668 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ668 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ668 fzero fzero = refl
orth₃₉ₗ668 fzero (fsuc fzero) = refl
orth₃₉ₗ668 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ668 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ668 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ668 = line-bound≡ B₃₉ A₃₉ₗ668 9 refl

--   叶 669: 路径 (10, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ669 : Fin 3 → Fin 1
s₃₉ₗ669 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 670: 路径 (10, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ670 : Fin 3 → Fin 1
s₃₉ₗ670 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 671: 路径 (10, 8, 7, 4, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ671 : Fin 1 → Fin 3 → Trit
A₃₉ₗ671 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ671 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ671 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ671 fzero fzero = refl
orth₃₉ₗ671 fzero (fsuc fzero) = refl
orth₃₉ₗ671 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ671 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ671 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ671 = line-bound≡ B₃₉ A₃₉ₗ671 9 refl

--   叶 672: 路径 (10, 8, 7, 4, 2, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ672 : Fin 3 → Fin 1
s₃₉ₗ672 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 673: 路径 (10, 8, 7, 4, 2, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ673 : Fin 3 → Fin 1
s₃₉ₗ673 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 674: 路径 (10, 8, 7, 4, 2, 1, 1), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ674 : Fin 1 → Fin 3 → Trit
A₃₉ₗ674 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ674 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ674 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ674 fzero fzero = refl
orth₃₉ₗ674 fzero (fsuc fzero) = refl
orth₃₉ₗ674 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ674 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ674 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ674 = line-bound≡ B₃₉ A₃₉ₗ674 9 refl

--   叶 675: 路径 (10, 8, 7, 4, 2, 2), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ675 : Fin 1 → Fin 3 → Trit
A₃₉ₗ675 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ675 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ675 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ675 fzero fzero = refl
orth₃₉ₗ675 fzero (fsuc fzero) = refl
orth₃₉ₗ675 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ675 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ675 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ675 = line-bound≡ B₃₉ A₃₉ₗ675 9 refl

--   叶 676: 路径 (10, 8, 7, 4, 3), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ676 : Fin 1 → Fin 3 → Trit
A₃₉ₗ676 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ676 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ676 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ676 fzero fzero = refl
orth₃₉ₗ676 fzero (fsuc fzero) = refl
orth₃₉ₗ676 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ676 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ676 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ676 = line-bound≡ B₃₉ A₃₉ₗ676 9 refl

--   叶 677: 路径 (10, 8, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ677 : Fin 3 → Fin 1
s₃₉ₗ677 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 678: 路径 (10, 8, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ678 : Fin 3 → Fin 1
s₃₉ₗ678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 679: 路径 (10, 8, 7, 4, 4, 1, 1), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ679 : Fin 1 → Fin 3 → Trit
A₃₉ₗ679 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ679 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ679 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ679 fzero fzero = refl
orth₃₉ₗ679 fzero (fsuc fzero) = refl
orth₃₉ₗ679 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ679 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ679 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ679 = line-bound≡ B₃₉ A₃₉ₗ679 9 refl

--   叶 680: 路径 (10, 8, 7, 4, 4, 2, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ680 : Fin 3 → Fin 1
s₃₉ₗ680 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 681: 路径 (10, 8, 7, 4, 4, 2, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ681 : Fin 3 → Fin 1
s₃₉ₗ681 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 682: 路径 (10, 8, 7, 4, 4, 2, 1, 1), 选格 [1, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ682 : Fin 1 → Fin 3 → Trit
A₃₉ₗ682 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ682 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ682 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ682 fzero fzero = refl
orth₃₉ₗ682 fzero (fsuc fzero) = refl
orth₃₉ₗ682 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ682 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ682 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ682 = line-bound≡ B₃₉ A₃₉ₗ682 9 refl

--   叶 683: 路径 (10, 8, 7, 4, 4, 2, 2), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ683 : Fin 1 → Fin 3 → Trit
A₃₉ₗ683 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ683 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ683 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ683 fzero fzero = refl
orth₃₉ₗ683 fzero (fsuc fzero) = refl
orth₃₉ₗ683 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ683 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ683 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ683 = line-bound≡ B₃₉ A₃₉ₗ683 9 refl

--   叶 684: 路径 (10, 8, 7, 4, 4, 3), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ684 : Fin 1 → Fin 3 → Trit
A₃₉ₗ684 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ684 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ684 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ684 fzero fzero = refl
orth₃₉ₗ684 fzero (fsuc fzero) = refl
orth₃₉ₗ684 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ684 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ684 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ684 = line-bound≡ B₃₉ A₃₉ₗ684 9 refl

--   叶 685: 路径 (10, 8, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ685 : Fin 3 → Fin 1
s₃₉ₗ685 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 686: 路径 (10, 8, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ686 : Fin 1 → Fin 1
s₃₉ₗ686 = (λ { fzero → fzero })

--   叶 687: 路径 (10, 8, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ687 : Fin 1 → Fin 1
s₃₉ₗ687 = (λ { fzero → fzero })

--   叶 688: 路径 (10, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ688 : Fin 2 → Fin 1
s₃₉ₗ688 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 689: 路径 (10, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ689 : Fin 2 → Fin 1
s₃₉ₗ689 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 690: 路径 (10, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ690 : Fin 3 → Fin 1
s₃₉ₗ690 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 691: 路径 (10, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ691 : Fin 3 → Fin 1
s₃₉ₗ691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 692: 路径 (10, 9, 1, 1), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ692 : Fin 1 → Fin 3 → Trit
A₃₉ₗ692 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ692 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ692 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ692 fzero fzero = refl
orth₃₉ₗ692 fzero (fsuc fzero) = refl
orth₃₉ₗ692 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ692 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ692 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ692 = line-bound≡ B₃₉ A₃₉ₗ692 9 refl

--   叶 693: 路径 (10, 9, 2), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ693 : Fin 1 → Fin 3 → Trit
A₃₉ₗ693 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ693 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ693 c k) ⊗ (ω₃₉ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ693 fzero fzero = refl
orth₃₉ₗ693 fzero (fsuc fzero) = refl
orth₃₉ₗ693 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ693 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ693 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ693 = line-bound≡ B₃₉ A₃₉ₗ693 9 refl

--   叶 694: 路径 (10, 9, 3, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ694 : Fin 3 → Fin 1
s₃₉ₗ694 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 695: 路径 (10, 9, 3, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ695 : Fin 3 → Fin 1
s₃₉ₗ695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 696: 路径 (10, 9, 3, 1, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ696 : Fin 1 → Fin 3 → Trit
A₃₉ₗ696 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ696 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ696 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ696 fzero fzero = refl
orth₃₉ₗ696 fzero (fsuc fzero) = refl
orth₃₉ₗ696 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ696 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ696 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ696 = line-bound≡ B₃₉ A₃₉ₗ696 9 refl

--   叶 697: 路径 (10, 9, 3, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ697 : Fin 1 → Fin 3 → Trit
A₃₉ₗ697 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ697 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ697 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ697 fzero fzero = refl
orth₃₉ₗ697 fzero (fsuc fzero) = refl
orth₃₉ₗ697 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ697 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ697 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ697 = line-bound≡ B₃₉ A₃₉ₗ697 9 refl

--   叶 698: 路径 (10, 9, 3, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ698 : Fin 1 → Fin 3 → Trit
A₃₉ₗ698 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ698 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ698 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ698 fzero fzero = refl
orth₃₉ₗ698 fzero (fsuc fzero) = refl
orth₃₉ₗ698 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ698 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ698 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ698 = line-bound≡ B₃₉ A₃₉ₗ698 9 refl

--   叶 699: 路径 (10, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ699 : Fin 3 → Fin 1
s₃₉ₗ699 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 700: 路径 (10, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ700 : Fin 3 → Fin 1
s₃₉ₗ700 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 701: 路径 (10, 9, 4, 1, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ701 : Fin 1 → Fin 3 → Trit
A₃₉ₗ701 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ701 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ701 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ701 fzero fzero = refl
orth₃₉ₗ701 fzero (fsuc fzero) = refl
orth₃₉ₗ701 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ701 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ701 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ701 = line-bound≡ B₃₉ A₃₉ₗ701 9 refl

--   叶 702: 路径 (10, 9, 4, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ702 : Fin 1 → Fin 3 → Trit
A₃₉ₗ702 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ702 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ702 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ702 fzero fzero = refl
orth₃₉ₗ702 fzero (fsuc fzero) = refl
orth₃₉ₗ702 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ702 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ702 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ702 = line-bound≡ B₃₉ A₃₉ₗ702 9 refl

--   叶 703: 路径 (10, 9, 4, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ703 : Fin 3 → Fin 1
s₃₉ₗ703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 704: 路径 (10, 9, 4, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ704 : Fin 3 → Fin 1
s₃₉ₗ704 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 705: 路径 (10, 9, 4, 3, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ705 : Fin 1 → Fin 3 → Trit
A₃₉ₗ705 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ705 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ705 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ705 fzero fzero = refl
orth₃₉ₗ705 fzero (fsuc fzero) = refl
orth₃₉ₗ705 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ705 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ705 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ705 = line-bound≡ B₃₉ A₃₉ₗ705 9 refl

--   叶 706: 路径 (10, 9, 4, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ706 : Fin 1 → Fin 3 → Trit
A₃₉ₗ706 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ706 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ706 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ706 fzero fzero = refl
orth₃₉ₗ706 fzero (fsuc fzero) = refl
orth₃₉ₗ706 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ706 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ706 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ706 = line-bound≡ B₃₉ A₃₉ₗ706 9 refl

--   叶 707: 路径 (10, 9, 4, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ707 : Fin 1 → Fin 3 → Trit
A₃₉ₗ707 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ707 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ707 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ707 fzero fzero = refl
orth₃₉ₗ707 fzero (fsuc fzero) = refl
orth₃₉ₗ707 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ707 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ707 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ707 = line-bound≡ B₃₉ A₃₉ₗ707 9 refl

--   叶 708: 路径 (10, 9, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ708 : Fin 3 → Fin 1
s₃₉ₗ708 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 709: 路径 (10, 9, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ709 : Fin 3 → Fin 1
s₃₉ₗ709 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 710: 路径 (10, 9, 4, 4, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ710 : Fin 1 → Fin 3 → Trit
A₃₉ₗ710 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ710 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ710 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ710 fzero fzero = refl
orth₃₉ₗ710 fzero (fsuc fzero) = refl
orth₃₉ₗ710 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ710 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ710 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ710 = line-bound≡ B₃₉ A₃₉ₗ710 9 refl

--   叶 711: 路径 (10, 9, 4, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ711 : Fin 1 → Fin 3 → Trit
A₃₉ₗ711 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ711 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ711 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ711 fzero fzero = refl
orth₃₉ₗ711 fzero (fsuc fzero) = refl
orth₃₉ₗ711 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ711 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ711 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ711 = line-bound≡ B₃₉ A₃₉ₗ711 9 refl

--   叶 712: 路径 (10, 9, 4, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ712 : Fin 3 → Fin 1
s₃₉ₗ712 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 713: 路径 (10, 9, 4, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ713 : Fin 3 → Fin 1
s₃₉ₗ713 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 714: 路径 (10, 9, 4, 4, 3, 1, 1), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ714 : Fin 1 → Fin 3 → Trit
A₃₉ₗ714 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ714 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ714 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ714 fzero fzero = refl
orth₃₉ₗ714 fzero (fsuc fzero) = refl
orth₃₉ₗ714 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ714 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ714 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ714 = line-bound≡ B₃₉ A₃₉ₗ714 9 refl

--   叶 715: 路径 (10, 9, 4, 4, 3, 2), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ715 : Fin 1 → Fin 3 → Trit
A₃₉ₗ715 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ715 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ715 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ715 fzero fzero = refl
orth₃₉ₗ715 fzero (fsuc fzero) = refl
orth₃₉ₗ715 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ715 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ715 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ715 = line-bound≡ B₃₉ A₃₉ₗ715 9 refl

--   叶 716: 路径 (10, 9, 4, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ716 : Fin 1 → Fin 3 → Trit
A₃₉ₗ716 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ716 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ716 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ716 fzero fzero = refl
orth₃₉ₗ716 fzero (fsuc fzero) = refl
orth₃₉ₗ716 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ716 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ716 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ716 = line-bound≡ B₃₉ A₃₉ₗ716 9 refl

--   叶 717: 路径 (10, 9, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ717 : Fin 3 → Fin 1
s₃₉ₗ717 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 718: 路径 (10, 9, 5), 选格 [2], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ718 : Fin 1 → Fin 1
s₃₉ₗ718 = (λ { fzero → fzero })

--   叶 719: 路径 (10, 9, 6), 选格 [2], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ719 : Fin 1 → Fin 1
s₃₉ₗ719 = (λ { fzero → fzero })

--   叶 720: 路径 (10, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ720 : Fin 3 → Fin 1
s₃₉ₗ720 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 721: 路径 (10, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ721 : Fin 3 → Fin 1
s₃₉ₗ721 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 722: 路径 (10, 9, 7, 1, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ722 : Fin 1 → Fin 3 → Trit
A₃₉ₗ722 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ722 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ722 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ722 fzero fzero = refl
orth₃₉ₗ722 fzero (fsuc fzero) = refl
orth₃₉ₗ722 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ722 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ722 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ722 = line-bound≡ B₃₉ A₃₉ₗ722 9 refl

--   叶 723: 路径 (10, 9, 7, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ723 : Fin 1 → Fin 3 → Trit
A₃₉ₗ723 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ723 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ723 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ723 fzero fzero = refl
orth₃₉ₗ723 fzero (fsuc fzero) = refl
orth₃₉ₗ723 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ723 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ723 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ723 = line-bound≡ B₃₉ A₃₉ₗ723 9 refl

--   叶 724: 路径 (10, 9, 7, 3, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ724 : Fin 3 → Fin 1
s₃₉ₗ724 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 725: 路径 (10, 9, 7, 3, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ725 : Fin 3 → Fin 1
s₃₉ₗ725 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 726: 路径 (10, 9, 7, 3, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ726 : Fin 1 → Fin 3 → Trit
A₃₉ₗ726 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ726 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ726 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ726 fzero fzero = refl
orth₃₉ₗ726 fzero (fsuc fzero) = refl
orth₃₉ₗ726 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ726 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ726 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ726 = line-bound≡ B₃₉ A₃₉ₗ726 9 refl

--   叶 727: 路径 (10, 9, 7, 3, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ727 : Fin 1 → Fin 3 → Trit
A₃₉ₗ727 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ727 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ727 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ727 fzero fzero = refl
orth₃₉ₗ727 fzero (fsuc fzero) = refl
orth₃₉ₗ727 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ727 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ727 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ727 = line-bound≡ B₃₉ A₃₉ₗ727 9 refl

--   叶 728: 路径 (10, 9, 7, 3, 3), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ728 : Fin 1 → Fin 3 → Trit
A₃₉ₗ728 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ728 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ728 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ728 fzero fzero = refl
orth₃₉ₗ728 fzero (fsuc fzero) = refl
orth₃₉ₗ728 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ728 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ728 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ728 = line-bound≡ B₃₉ A₃₉ₗ728 9 refl

--   叶 729: 路径 (10, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ729 : Fin 3 → Fin 1
s₃₉ₗ729 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 730: 路径 (10, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ730 : Fin 3 → Fin 1
s₃₉ₗ730 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 731: 路径 (10, 9, 7, 4, 1, 1), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ731 : Fin 1 → Fin 3 → Trit
A₃₉ₗ731 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ731 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ731 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ731 fzero fzero = refl
orth₃₉ₗ731 fzero (fsuc fzero) = refl
orth₃₉ₗ731 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ731 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ731 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ731 = line-bound≡ B₃₉ A₃₉ₗ731 9 refl

--   叶 732: 路径 (10, 9, 7, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ732 : Fin 1 → Fin 3 → Trit
A₃₉ₗ732 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ732 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ732 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ732 fzero fzero = refl
orth₃₉ₗ732 fzero (fsuc fzero) = refl
orth₃₉ₗ732 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ732 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ732 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ732 = line-bound≡ B₃₉ A₃₉ₗ732 9 refl

--   叶 733: 路径 (10, 9, 7, 4, 3, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ733 : Fin 3 → Fin 1
s₃₉ₗ733 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 734: 路径 (10, 9, 7, 4, 3, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ734 : Fin 3 → Fin 1
s₃₉ₗ734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 735: 路径 (10, 9, 7, 4, 3, 1, 1), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ735 : Fin 1 → Fin 3 → Trit
A₃₉ₗ735 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ735 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ735 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ735 fzero fzero = refl
orth₃₉ₗ735 fzero (fsuc fzero) = refl
orth₃₉ₗ735 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ735 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ735 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ735 = line-bound≡ B₃₉ A₃₉ₗ735 9 refl

--   叶 736: 路径 (10, 9, 7, 4, 3, 2), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ736 : Fin 1 → Fin 3 → Trit
A₃₉ₗ736 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ736 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ736 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ736 fzero fzero = refl
orth₃₉ₗ736 fzero (fsuc fzero) = refl
orth₃₉ₗ736 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ736 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ736 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ736 = line-bound≡ B₃₉ A₃₉ₗ736 9 refl

--   叶 737: 路径 (10, 9, 7, 4, 3, 3), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ737 : Fin 1 → Fin 3 → Trit
A₃₉ₗ737 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ737 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ737 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ737 fzero fzero = refl
orth₃₉ₗ737 fzero (fsuc fzero) = refl
orth₃₉ₗ737 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ737 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ737 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ737 = line-bound≡ B₃₉ A₃₉ₗ737 9 refl

--   叶 738: 路径 (10, 9, 7, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ738 : Fin 3 → Fin 1
s₃₉ₗ738 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 739: 路径 (10, 9, 7, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ739 : Fin 3 → Fin 1
s₃₉ₗ739 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 740: 路径 (10, 9, 7, 4, 4, 1, 1), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ740 : Fin 1 → Fin 3 → Trit
A₃₉ₗ740 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ740 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ740 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ740 fzero fzero = refl
orth₃₉ₗ740 fzero (fsuc fzero) = refl
orth₃₉ₗ740 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ740 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ740 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ740 = line-bound≡ B₃₉ A₃₉ₗ740 9 refl

--   叶 741: 路径 (10, 9, 7, 4, 4, 2), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ741 : Fin 1 → Fin 3 → Trit
A₃₉ₗ741 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ741 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ741 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ741 fzero fzero = refl
orth₃₉ₗ741 fzero (fsuc fzero) = refl
orth₃₉ₗ741 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ741 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ741 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ741 = line-bound≡ B₃₉ A₃₉ₗ741 9 refl

--   叶 742: 路径 (10, 9, 7, 4, 4, 3, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ742 : Fin 3 → Fin 1
s₃₉ₗ742 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 743: 路径 (10, 9, 7, 4, 4, 3, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ743 : Fin 3 → Fin 1
s₃₉ₗ743 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 744: 路径 (10, 9, 7, 4, 4, 3, 1, 1), 选格 [1, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ744 : Fin 1 → Fin 3 → Trit
A₃₉ₗ744 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ744 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ744 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ744 fzero fzero = refl
orth₃₉ₗ744 fzero (fsuc fzero) = refl
orth₃₉ₗ744 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ744 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ744 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ744 = line-bound≡ B₃₉ A₃₉ₗ744 9 refl

--   叶 745: 路径 (10, 9, 7, 4, 4, 3, 2), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ745 : Fin 1 → Fin 3 → Trit
A₃₉ₗ745 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ745 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ745 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ745 fzero fzero = refl
orth₃₉ₗ745 fzero (fsuc fzero) = refl
orth₃₉ₗ745 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ745 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ745 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ745 = line-bound≡ B₃₉ A₃₉ₗ745 9 refl

--   叶 746: 路径 (10, 9, 7, 4, 4, 3, 3), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ746 : Fin 1 → Fin 3 → Trit
A₃₉ₗ746 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ746 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ746 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ746 fzero fzero = refl
orth₃₉ₗ746 fzero (fsuc fzero) = refl
orth₃₉ₗ746 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ746 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ746 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ746 = line-bound≡ B₃₉ A₃₉ₗ746 9 refl

--   叶 747: 路径 (10, 9, 7, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ747 : Fin 3 → Fin 1
s₃₉ₗ747 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 748: 路径 (10, 9, 7, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ748 : Fin 1 → Fin 1
s₃₉ₗ748 = (λ { fzero → fzero })

--   叶 749: 路径 (10, 9, 7, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ749 : Fin 1 → Fin 1
s₃₉ₗ749 = (λ { fzero → fzero })

--   叶 750: 路径 (10, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ750 : Fin 2 → Fin 1
s₃₉ₗ750 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 751: 路径 (10, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ751 : Fin 3 → Fin 1
s₃₉ₗ751 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 752: 路径 (10, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ752 : Fin 3 → Fin 1
s₃₉ₗ752 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 753: 路径 (10, 9, 8, 1, 1), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ753 : Fin 1 → Fin 3 → Trit
A₃₉ₗ753 fzero = vec₃ T₂ T₁ T₀
orth₃₉ₗ753 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ753 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ753 fzero fzero = refl
orth₃₉ₗ753 fzero (fsuc fzero) = refl
orth₃₉ₗ753 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ753 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ753 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ753 = line-bound≡ B₃₉ A₃₉ₗ753 9 refl

--   叶 754: 路径 (10, 9, 8, 2), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ754 : Fin 1 → Fin 3 → Trit
A₃₉ₗ754 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ754 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ754 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ754 fzero fzero = refl
orth₃₉ₗ754 fzero (fsuc fzero) = refl
orth₃₉ₗ754 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ754 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ754 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ754 = line-bound≡ B₃₉ A₃₉ₗ754 9 refl

--   叶 755: 路径 (10, 9, 8, 3), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ755 : Fin 1 → Fin 3 → Trit
A₃₉ₗ755 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ755 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ755 c k) ⊗ (ω₃₉ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ755 fzero fzero = refl
orth₃₉ₗ755 fzero (fsuc fzero) = refl
orth₃₉ₗ755 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ755 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ755 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ755 = line-bound≡ B₃₉ A₃₉ₗ755 9 refl

--   叶 756: 路径 (10, 9, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ756 : Fin 3 → Fin 1
s₃₉ₗ756 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 757: 路径 (10, 9, 8, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ757 : Fin 3 → Fin 1
s₃₉ₗ757 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 758: 路径 (10, 9, 8, 4, 1, 1), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ758 : Fin 1 → Fin 3 → Trit
A₃₉ₗ758 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ758 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ758 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ758 fzero fzero = refl
orth₃₉ₗ758 fzero (fsuc fzero) = refl
orth₃₉ₗ758 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ758 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ758 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ758 = line-bound≡ B₃₉ A₃₉ₗ758 9 refl

--   叶 759: 路径 (10, 9, 8, 4, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ759 : Fin 1 → Fin 3 → Trit
A₃₉ₗ759 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ759 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ759 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ759 fzero fzero = refl
orth₃₉ₗ759 fzero (fsuc fzero) = refl
orth₃₉ₗ759 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ759 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ759 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ759 = line-bound≡ B₃₉ A₃₉ₗ759 9 refl

--   叶 760: 路径 (10, 9, 8, 4, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ760 : Fin 1 → Fin 3 → Trit
A₃₉ₗ760 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ760 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ760 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ760 fzero fzero = refl
orth₃₉ₗ760 fzero (fsuc fzero) = refl
orth₃₉ₗ760 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ760 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ760 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ760 = line-bound≡ B₃₉ A₃₉ₗ760 9 refl

--   叶 761: 路径 (10, 9, 8, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ761 : Fin 3 → Fin 1
s₃₉ₗ761 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 762: 路径 (10, 9, 8, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ762 : Fin 3 → Fin 1
s₃₉ₗ762 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 763: 路径 (10, 9, 8, 4, 4, 1, 1), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ763 : Fin 1 → Fin 3 → Trit
A₃₉ₗ763 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ763 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ763 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ763 fzero fzero = refl
orth₃₉ₗ763 fzero (fsuc fzero) = refl
orth₃₉ₗ763 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ763 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ763 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ763 = line-bound≡ B₃₉ A₃₉ₗ763 9 refl

--   叶 764: 路径 (10, 9, 8, 4, 4, 2), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ764 : Fin 1 → Fin 3 → Trit
A₃₉ₗ764 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ764 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ764 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ764 fzero fzero = refl
orth₃₉ₗ764 fzero (fsuc fzero) = refl
orth₃₉ₗ764 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ764 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ764 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ764 = line-bound≡ B₃₉ A₃₉ₗ764 9 refl

--   叶 765: 路径 (10, 9, 8, 4, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ765 : Fin 1 → Fin 3 → Trit
A₃₉ₗ765 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ765 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ765 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ765 fzero fzero = refl
orth₃₉ₗ765 fzero (fsuc fzero) = refl
orth₃₉ₗ765 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ765 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ765 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ765 = line-bound≡ B₃₉ A₃₉ₗ765 9 refl

--   叶 766: 路径 (10, 9, 8, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ766 : Fin 3 → Fin 1
s₃₉ₗ766 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 767: 路径 (10, 9, 8, 5), 选格 [3], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ767 : Fin 1 → Fin 1
s₃₉ₗ767 = (λ { fzero → fzero })

--   叶 768: 路径 (10, 9, 8, 6), 选格 [3], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ768 : Fin 1 → Fin 1
s₃₉ₗ768 = (λ { fzero → fzero })

--   叶 769: 路径 (10, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ769 : Fin 3 → Fin 1
s₃₉ₗ769 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 770: 路径 (10, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ770 : Fin 3 → Fin 1
s₃₉ₗ770 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 771: 路径 (10, 9, 8, 7, 1, 1), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ771 : Fin 1 → Fin 3 → Trit
A₃₉ₗ771 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ771 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ771 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ771 fzero fzero = refl
orth₃₉ₗ771 fzero (fsuc fzero) = refl
orth₃₉ₗ771 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ771 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ771 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ771 = line-bound≡ B₃₉ A₃₉ₗ771 9 refl

--   叶 772: 路径 (10, 9, 8, 7, 2), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ772 : Fin 1 → Fin 3 → Trit
A₃₉ₗ772 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ772 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ772 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ772 fzero fzero = refl
orth₃₉ₗ772 fzero (fsuc fzero) = refl
orth₃₉ₗ772 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ772 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ772 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ772 = line-bound≡ B₃₉ A₃₉ₗ772 9 refl

--   叶 773: 路径 (10, 9, 8, 7, 3), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ773 : Fin 1 → Fin 3 → Trit
A₃₉ₗ773 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ773 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ773 c k) ⊗ (ω₃₉ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₃₉ₗ773 fzero fzero = refl
orth₃₉ₗ773 fzero (fsuc fzero) = refl
orth₃₉ₗ773 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ773 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ773 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ773 = line-bound≡ B₃₉ A₃₉ₗ773 9 refl

--   叶 774: 路径 (10, 9, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ774 : Fin 3 → Fin 1
s₃₉ₗ774 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 775: 路径 (10, 9, 8, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ775 : Fin 3 → Fin 1
s₃₉ₗ775 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 776: 路径 (10, 9, 8, 7, 4, 1, 1), 选格 [2, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ776 : Fin 1 → Fin 3 → Trit
A₃₉ₗ776 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ776 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ776 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ776 fzero fzero = refl
orth₃₉ₗ776 fzero (fsuc fzero) = refl
orth₃₉ₗ776 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ776 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ776 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ776 = line-bound≡ B₃₉ A₃₉ₗ776 9 refl

--   叶 777: 路径 (10, 9, 8, 7, 4, 2), 选格 [0, 1, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ777 : Fin 1 → Fin 3 → Trit
A₃₉ₗ777 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ777 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ777 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ777 fzero fzero = refl
orth₃₉ₗ777 fzero (fsuc fzero) = refl
orth₃₉ₗ777 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ777 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ777 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ777 = line-bound≡ B₃₉ A₃₉ₗ777 9 refl

--   叶 778: 路径 (10, 9, 8, 7, 4, 3), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ778 : Fin 1 → Fin 3 → Trit
A₃₉ₗ778 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ778 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ778 c k) ⊗ (ω₃₉ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₃₉ₗ778 fzero fzero = refl
orth₃₉ₗ778 fzero (fsuc fzero) = refl
orth₃₉ₗ778 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ778 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ778 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ778 = line-bound≡ B₃₉ A₃₉ₗ778 9 refl

--   叶 779: 路径 (10, 9, 8, 7, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ779 : Fin 3 → Fin 1
s₃₉ₗ779 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 780: 路径 (10, 9, 8, 7, 4, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 7（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ780 : Fin 3 → Fin 1
s₃₉ₗ780 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 781: 路径 (10, 9, 8, 7, 4, 4, 1, 1), 选格 [2, 6, 7], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ781 : Fin 1 → Fin 3 → Trit
A₃₉ₗ781 fzero = vec₃ T₁ T₁ T₀
orth₃₉ₗ781 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ781 c k) ⊗ (ω₃₉ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ781 fzero fzero = refl
orth₃₉ₗ781 fzero (fsuc fzero) = refl
orth₃₉ₗ781 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ781 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ781 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ781 = line-bound≡ B₃₉ A₃₉ₗ781 9 refl

--   叶 782: 路径 (10, 9, 8, 7, 4, 4, 2), 选格 [0, 1, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ782 : Fin 1 → Fin 3 → Trit
A₃₉ₗ782 fzero = vec₃ T₂ T₂ T₁
orth₃₉ₗ782 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ782 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc fzero))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero q)) k)) ≡ T₀
orth₃₉ₗ782 fzero fzero = refl
orth₃₉ₗ782 fzero (fsuc fzero) = refl
orth₃₉ₗ782 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ782 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ782 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ782 = line-bound≡ B₃₉ A₃₉ₗ782 9 refl

--   叶 783: 路径 (10, 9, 8, 7, 4, 4, 3), 选格 [0, 2, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₃₉ₗ783 : Fin 1 → Fin 3 → Trit
A₃₉ₗ783 fzero = vec₃ T₁ T₂ T₁
orth₃₉ₗ783 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₃₉ₗ783 c k) ⊗ (ω₃₉ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc fzero)))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero q)) k)) ≡ T₀
orth₃₉ₗ783 fzero fzero = refl
orth₃₉ₗ783 fzero (fsuc fzero) = refl
orth₃₉ₗ783 fzero (fsuc (fsuc fzero)) = refl
hyp₃₉ₗ783 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₉ₗ783 c k) ⊗ (T₃₉ k y z))) r → 9 ≤ r
hyp₃₉ₗ783 = line-bound≡ B₃₉ A₃₉ₗ783 9 refl

--   叶 784: 路径 (10, 9, 8, 7, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 9（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₃₉ₗ784 : Fin 3 → Fin 1
s₃₉ₗ784 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 785: 路径 (10, 9, 8, 7, 5), 选格 [4], 平面, 块 5; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ785 : Fin 1 → Fin 1
s₃₉ₗ785 = (λ { fzero → fzero })

--   叶 786: 路径 (10, 9, 8, 7, 6), 选格 [4], 平面, 块 6; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₃₉ₗ786 : Fin 1 → Fin 1
s₃₉ₗ786 = (λ { fzero → fzero })

--   叶 787: 路径 (10, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ787 : Fin 2 → Fin 1
s₃₉ₗ787 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 788: 路径 (10, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ788 : Fin 2 → Fin 1
s₃₉ₗ788 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 789: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₃₉ₗ789 : Fin 2 → Fin 1
s₃₉ₗ789 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 790: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₃₉ₗ790 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₃₉ₚ10 c k) ⊗ (ω₃₉ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₃₉ₗ790 fzero fzero = refl
orth₃₉ₗ790 fzero (fsuc fzero) = refl
orth₃₉ₗ790 (fsuc fzero) fzero = refl
orth₃₉ₗ790 (fsuc fzero) (fsuc fzero) = refl

sub₃₉k₀t₁₀ : BT 13 12 3 ω₃₉ (Pos 3) (Out 3) T₃₉ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))
sub₃₉k₀t₁₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₃₉ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₃₉ₗ790 10 hyp₃₉ₚ10 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ789 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ788 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ787 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ786 (λ { fzero → refl }) ≤-refl)
              , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ785 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ784 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , leaf 1 3 A₃₉ₗ783 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ783 9 hyp₃₉ₗ783 ≤-refl
                    , leaf 1 3 A₃₉ₗ782 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ782 9 hyp₃₉ₗ782 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ781 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ781 9 hyp₃₉ₗ781 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ780 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ779 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ778 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ778 9 hyp₃₉ₗ778 ≤-refl
                 , leaf 1 3 A₃₉ₗ777 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ777 9 hyp₃₉ₗ777 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ776 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ776 9 hyp₃₉ₗ776 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ775 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ774 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ773 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ773 9 hyp₃₉ₗ773 ≤-refl
              , leaf 1 3 A₃₉ₗ772 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ772 9 hyp₃₉ₗ772 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ771 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ771 9 hyp₃₉ₗ771 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ770 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ769 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ768 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ767 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ766 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ765 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ765 9 hyp₃₉ₗ765 ≤-refl
                 , leaf 1 3 A₃₉ₗ764 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ764 9 hyp₃₉ₗ764 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ763 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ763 9 hyp₃₉ₗ763 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ762 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ761 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ760 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ760 9 hyp₃₉ₗ760 ≤-refl
              , leaf 1 3 A₃₉ₗ759 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ759 9 hyp₃₉ₗ759 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ758 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ758 9 hyp₃₉ₗ758 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ757 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ756 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ755 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ755 9 hyp₃₉ₗ755 ≤-refl
           , leaf 1 3 A₃₉ₗ754 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ754 9 hyp₃₉ₗ754 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ753 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ753 9 hyp₃₉ₗ753 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ752 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ751 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ750 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ749 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ748 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ747 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ746 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ746 9 hyp₃₉ₗ746 ≤-refl
                    , leaf 1 3 A₃₉ₗ745 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ745 9 hyp₃₉ₗ745 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ744 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ744 9 hyp₃₉ₗ744 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ743 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ742 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₃₉ₗ741 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ741 9 hyp₃₉ₗ741 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ740 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ740 9 hyp₃₉ₗ740 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ739 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ738 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ737 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ737 9 hyp₃₉ₗ737 ≤-refl
                 , leaf 1 3 A₃₉ₗ736 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ736 9 hyp₃₉ₗ736 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ735 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ735 9 hyp₃₉ₗ735 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ733 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ732 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ732 9 hyp₃₉ₗ732 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ731 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ731 9 hyp₃₉ₗ731 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ730 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ729 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ728 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ728 9 hyp₃₉ₗ728 ≤-refl
              , leaf 1 3 A₃₉ₗ727 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ727 9 hyp₃₉ₗ727 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ726 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ726 9 hyp₃₉ₗ726 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ725 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ724 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ723 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ723 9 hyp₃₉ₗ723 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ722 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ722 9 hyp₃₉ₗ722 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ721 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ720 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ719 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ718 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ717 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ716 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ716 9 hyp₃₉ₗ716 ≤-refl
                 , leaf 1 3 A₃₉ₗ715 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ715 9 hyp₃₉ₗ715 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ714 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ714 9 hyp₃₉ₗ714 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ713 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ712 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ711 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ711 9 hyp₃₉ₗ711 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ710 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ710 9 hyp₃₉ₗ710 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ709 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ708 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ707 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ707 9 hyp₃₉ₗ707 ≤-refl
              , leaf 1 3 A₃₉ₗ706 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ706 9 hyp₃₉ₗ706 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ705 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ705 9 hyp₃₉ₗ705 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ704 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ702 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ702 9 hyp₃₉ₗ702 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ701 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ701 9 hyp₃₉ₗ701 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ700 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ699 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ698 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ698 9 hyp₃₉ₗ698 ≤-refl
           , leaf 1 3 A₃₉ₗ697 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ697 9 hyp₃₉ₗ697 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ696 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ696 9 hyp₃₉ₗ696 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ694 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₉ₗ693 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ693 9 hyp₃₉ₗ693 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ692 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ692 9 hyp₃₉ₗ692 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ690 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ689 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ688 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ687 (λ { fzero → refl }) ≤-refl)
           , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ686 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ685 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , leaf 1 3 A₃₉ₗ684 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ684 9 hyp₃₉ₗ684 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ683 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ683 9 hyp₃₉ₗ683 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 3 A₃₉ₗ682 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ682 9 hyp₃₉ₗ682 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ681 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ680 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ679 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ679 9 hyp₃₉ₗ679 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ677 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₃₉ₗ676 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ676 9 hyp₃₉ₗ676 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ675 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ675 9 hyp₃₉ₗ675 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ674 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ674 9 hyp₃₉ₗ674 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ673 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ672 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ671 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ671 9 hyp₃₉ₗ671 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ670 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ669 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ668 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ668 9 hyp₃₉ₗ668 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ667 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ667 9 hyp₃₉ₗ667 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ666 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ666 9 hyp₃₉ₗ666 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ665 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ664 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ663 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ663 9 hyp₃₉ₗ663 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ662 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ660 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ659 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ658 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , leaf 1 3 A₃₉ₗ657 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ657 9 hyp₃₉ₗ657 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ656 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ656 9 hyp₃₉ₗ656 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ655 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ655 9 hyp₃₉ₗ655 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ652 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ652 9 hyp₃₉ₗ652 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ650 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₃₉ₗ649 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ649 9 hyp₃₉ₗ649 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ648 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ648 9 hyp₃₉ₗ648 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ647 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ647 9 hyp₃₉ₗ647 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ645 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ644 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ644 9 hyp₃₉ₗ644 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ643 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ642 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₃₉ₗ641 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ641 9 hyp₃₉ₗ641 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ640 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ640 9 hyp₃₉ₗ640 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ639 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ639 9 hyp₃₉ₗ639 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ638 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ637 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ636 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ636 9 hyp₃₉ₗ636 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ635 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₃₉ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₃₉ₗ633 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ632 (λ { fzero → refl }) ≤-refl)
        , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ631 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ630 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ629 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ629 9 hyp₃₉ₗ629 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₃₉ₗ628 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ628 9 hyp₃₉ₗ628 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 6 A₃₉ₗ627 (M₃₉ₗ627) (M₃₉ₗ627-inj) orth₃₉ₗ627 6 hyp₃₉ₗ627 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ626 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₃₉ₗ624 (M₃₉ₗ624) (M₃₉ₗ624-inj) orth₃₉ₗ624 6 hyp₃₉ₗ624 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ622 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ621 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ621 9 hyp₃₉ₗ621 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₃₉ₗ620 (M₃₉ₗ620) (M₃₉ₗ620-inj) orth₃₉ₗ620 6 hyp₃₉ₗ620 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 6 A₃₉ₗ617 (M₃₉ₗ617) (M₃₉ₗ617-inj) orth₃₉ₗ617 6 hyp₃₉ₗ617 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ614 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ614 9 hyp₃₉ₗ614 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ613 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ613 9 hyp₃₉ₗ613 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ612 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ610 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ609 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ608 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ607 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ605 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ604 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ604 9 hyp₃₉ₗ604 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ603 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ602 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ599 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ598 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ597 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ596 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ595 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ595 9 hyp₃₉ₗ595 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ594 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ594 9 hyp₃₉ₗ594 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ591 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ590 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ589 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ585 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ585 9 hyp₃₉ₗ585 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ584 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ582 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ578 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ577 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₃₉ₚ6 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ576 (λ { fzero → refl }) ≤-refl)
     , (lf₃₉ₚ5 (tab₁ fzero) (tab₁-inj fzero) s₃₉ₗ575 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ573 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ573 9 hyp₃₉ₗ573 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₃₉ₗ572 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ572 9 hyp₃₉ₗ572 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ570 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ569 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ568 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ564 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ563 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ563 9 hyp₃₉ₗ563 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ562 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ561 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ554 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ554 9 hyp₃₉ₗ554 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₃₉ₗ553 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ553 9 hyp₃₉ₗ553 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ552 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ551 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ544 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ544 9 hyp₃₉ₗ544 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ540 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ539 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ535 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ535 9 hyp₃₉ₗ535 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₃₉ₗ534 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ534 9 hyp₃₉ₗ534 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ528 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ526 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₃₉ₗ525 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₃₉ₗ525 9 hyp₃₉ₗ525 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ520 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ519 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₃₉ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₃₉ₗ517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

