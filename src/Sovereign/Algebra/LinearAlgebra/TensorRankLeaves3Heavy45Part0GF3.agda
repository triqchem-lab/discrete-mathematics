{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45Part0GF3
-- M55 重条目分册 45 的树的第 0 部分（950 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy45DataGF3; 主模块 TensorRankLeaves3Heavy45GF3 把各部分接回去并给出 V₄₅-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy45Part0GF3 where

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
-- 树的第 0 部分: 950 片叶子, 11 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (0), 1 片叶子
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ0 : Fin 3 → Fin 1
s₄₅ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₄₅k₀t₀ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ fzero) (suc zero)
sub₄₅k₀t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
       )
    )

-- 子树 1: 路径 (1), 3 片叶子
--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ1 : Fin 3 → Fin 1
s₄₅ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ2 : Fin 3 → Fin 1
s₄₅ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (1, 1, 1), 选格 [0, 1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ3 : Fin 3 → Fin 1
s₄₅ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₄₅k₀t₁ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc fzero)) (suc (suc zero))
sub₄₅k₀t₁ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 2: 路径 (2), 1 片叶子
--   叶 4: 路径 (2), 选格 [0], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ4 : Fin 1 → Fin 1
s₄₅ₗ4 = (λ { fzero → fzero })

sub₄₅k₀t₂ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc fzero))) (suc (suc (suc zero)))
sub₄₅k₀t₂ = (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ4 (λ { fzero → refl }) ≤-refl)

-- 子树 3: 路径 (3), 1 片叶子
--   叶 5: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ5 : Fin 1 → Fin 1
s₄₅ₗ5 = (λ { fzero → fzero })

sub₄₅k₀t₃ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc fzero)))) (suc (suc (suc (suc zero))))
sub₄₅k₀t₃ = (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ5 (λ { fzero → refl }) ≤-refl)

-- 子树 4: 路径 (4), 13 片叶子
--   叶 6: 路径 (4, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ6 : Fin 3 → Fin 1
s₄₅ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 7: 路径 (4, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ7 : Fin 3 → Fin 1
s₄₅ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (4, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ8 : Fin 3 → Fin 1
s₄₅ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 9: 路径 (4, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ9 : Fin 3 → Fin 1
s₄₅ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 10: 路径 (4, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ10 : Fin 1 → Fin 1
s₄₅ₗ10 = (λ { fzero → fzero })

--   叶 11: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ11 : Fin 1 → Fin 1
s₄₅ₗ11 = (λ { fzero → fzero })

--   叶 12: 路径 (4, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ12 : Fin 3 → Fin 1
s₄₅ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 13: 路径 (4, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ13 : Fin 3 → Fin 1
s₄₅ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 14: 路径 (4, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ14 : Fin 3 → Fin 1
s₄₅ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (4, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ15 : Fin 3 → Fin 1
s₄₅ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 16: 路径 (4, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ16 : Fin 1 → Fin 1
s₄₅ₗ16 = (λ { fzero → fzero })

--   叶 17: 路径 (4, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ17 : Fin 1 → Fin 1
s₄₅ₗ17 = (λ { fzero → fzero })

--   叶 18: 路径 (4, 4, 4), 选格 [0, 1, 2], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ18 : Fin 3 → Fin 1
s₄₅ₗ18 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₄₅k₀t₄ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (suc (suc (suc (suc (suc zero)))))
sub₄₅k₀t₄ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ18 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ17 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ16 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ11 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ10 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 5: 路径 (5), 39 片叶子
--   叶 19: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ19 : Fin 3 → Fin 1
s₄₅ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (5, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ20 : Fin 3 → Fin 1
s₄₅ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 21: 路径 (5, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ21 : Fin 3 → Fin 1
s₄₅ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 22: 路径 (5, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ22 : Fin 3 → Fin 1
s₄₅ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 23: 路径 (5, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ23 : Fin 1 → Fin 1
s₄₅ₗ23 = (λ { fzero → fzero })

--   叶 24: 路径 (5, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ24 : Fin 1 → Fin 1
s₄₅ₗ24 = (λ { fzero → fzero })

--   叶 25: 路径 (5, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ25 : Fin 3 → Fin 1
s₄₅ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 26: 路径 (5, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ26 : Fin 3 → Fin 1
s₄₅ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 27: 路径 (5, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ27 : Fin 3 → Fin 1
s₄₅ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 28: 路径 (5, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ28 : Fin 3 → Fin 1
s₄₅ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 29: 路径 (5, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ29 : Fin 1 → Fin 1
s₄₅ₗ29 = (λ { fzero → fzero })

--   叶 30: 路径 (5, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ30 : Fin 1 → Fin 1
s₄₅ₗ30 = (λ { fzero → fzero })

--   叶 31: 路径 (5, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ31 : Fin 3 → Fin 1
s₄₅ₗ31 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 32: 路径 (5, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ32 : Fin 3 → Fin 1
s₄₅ₗ32 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 33: 路径 (5, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ33 : Fin 3 → Fin 1
s₄₅ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 34: 路径 (5, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ34 : Fin 3 → Fin 1
s₄₅ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 35: 路径 (5, 4, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ35 : Fin 1 → Fin 1
s₄₅ₗ35 = (λ { fzero → fzero })

--   叶 36: 路径 (5, 4, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ36 : Fin 1 → Fin 1
s₄₅ₗ36 = (λ { fzero → fzero })

--   叶 37: 路径 (5, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ37 : Fin 3 → Fin 1
s₄₅ₗ37 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 38: 路径 (5, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ38 : Fin 3 → Fin 1
s₄₅ₗ38 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 39: 路径 (5, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ39 : Fin 3 → Fin 1
s₄₅ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 40: 路径 (5, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ40 : Fin 3 → Fin 1
s₄₅ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 41: 路径 (5, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ41 : Fin 3 → Fin 1
s₄₅ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 42: 路径 (5, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ42 : Fin 1 → Fin 1
s₄₅ₗ42 = (λ { fzero → fzero })

--   叶 43: 路径 (5, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ43 : Fin 1 → Fin 1
s₄₅ₗ43 = (λ { fzero → fzero })

--   叶 44: 路径 (5, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ44 : Fin 3 → Fin 1
s₄₅ₗ44 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 45: 路径 (5, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ45 : Fin 3 → Fin 1
s₄₅ₗ45 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 46: 路径 (5, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ46 : Fin 3 → Fin 1
s₄₅ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 47: 路径 (5, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ47 : Fin 3 → Fin 1
s₄₅ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 48: 路径 (5, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ48 : Fin 1 → Fin 1
s₄₅ₗ48 = (λ { fzero → fzero })

--   叶 49: 路径 (5, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ49 : Fin 1 → Fin 1
s₄₅ₗ49 = (λ { fzero → fzero })

--   叶 50: 路径 (5, 5, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ50 : Fin 3 → Fin 1
s₄₅ₗ50 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 51: 路径 (5, 5, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ51 : Fin 3 → Fin 1
s₄₅ₗ51 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 52: 路径 (5, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ52 : Fin 3 → Fin 1
s₄₅ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 53: 路径 (5, 5, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ53 : Fin 3 → Fin 1
s₄₅ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 54: 路径 (5, 5, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ54 : Fin 1 → Fin 1
s₄₅ₗ54 = (λ { fzero → fzero })

--   叶 55: 路径 (5, 5, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ55 : Fin 1 → Fin 1
s₄₅ₗ55 = (λ { fzero → fzero })

--   叶 56: 路径 (5, 5, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ56 : Fin 3 → Fin 1
s₄₅ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 57: 路径 (5, 5, 5), 选格 [0, 1, 2], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ57 : Fin 3 → Fin 1
s₄₅ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₄₅k₀t₅ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (suc (suc (suc (suc (suc (suc zero))))))
sub₄₅k₀t₅ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ55 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ54 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ51 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ50 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ49 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ48 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ45 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ44 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ43 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ42 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ38 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ37 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ36 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ35 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ32 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ31 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ30 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ29 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ24 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ23 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 6: 路径 (6), 117 片叶子
--   叶 58: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ58 : Fin 3 → Fin 1
s₄₅ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 59: 路径 (6, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ59 : Fin 3 → Fin 1
s₄₅ₗ59 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 60: 路径 (6, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ60 : Fin 3 → Fin 1
s₄₅ₗ60 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 61: 路径 (6, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ61 : Fin 3 → Fin 1
s₄₅ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 62: 路径 (6, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ62 : Fin 1 → Fin 1
s₄₅ₗ62 = (λ { fzero → fzero })

--   叶 63: 路径 (6, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ63 : Fin 1 → Fin 1
s₄₅ₗ63 = (λ { fzero → fzero })

--   叶 64: 路径 (6, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ64 : Fin 3 → Fin 1
s₄₅ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 65: 路径 (6, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ65 : Fin 3 → Fin 1
s₄₅ₗ65 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 66: 路径 (6, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ66 : Fin 3 → Fin 1
s₄₅ₗ66 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 67: 路径 (6, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ67 : Fin 3 → Fin 1
s₄₅ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 68: 路径 (6, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ68 : Fin 1 → Fin 1
s₄₅ₗ68 = (λ { fzero → fzero })

--   叶 69: 路径 (6, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ69 : Fin 1 → Fin 1
s₄₅ₗ69 = (λ { fzero → fzero })

--   叶 70: 路径 (6, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ70 : Fin 3 → Fin 1
s₄₅ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (6, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ71 : Fin 3 → Fin 1
s₄₅ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 72: 路径 (6, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ72 : Fin 3 → Fin 1
s₄₅ₗ72 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 73: 路径 (6, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ73 : Fin 3 → Fin 1
s₄₅ₗ73 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 74: 路径 (6, 4, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ74 : Fin 1 → Fin 1
s₄₅ₗ74 = (λ { fzero → fzero })

--   叶 75: 路径 (6, 4, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ75 : Fin 1 → Fin 1
s₄₅ₗ75 = (λ { fzero → fzero })

--   叶 76: 路径 (6, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ76 : Fin 3 → Fin 1
s₄₅ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 77: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ77 : Fin 3 → Fin 1
s₄₅ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 78: 路径 (6, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ78 : Fin 3 → Fin 1
s₄₅ₗ78 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 79: 路径 (6, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ79 : Fin 3 → Fin 1
s₄₅ₗ79 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 80: 路径 (6, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ80 : Fin 3 → Fin 1
s₄₅ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 81: 路径 (6, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ81 : Fin 1 → Fin 1
s₄₅ₗ81 = (λ { fzero → fzero })

--   叶 82: 路径 (6, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ82 : Fin 1 → Fin 1
s₄₅ₗ82 = (λ { fzero → fzero })

--   叶 83: 路径 (6, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ83 : Fin 3 → Fin 1
s₄₅ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 84: 路径 (6, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ84 : Fin 3 → Fin 1
s₄₅ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 85: 路径 (6, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ85 : Fin 3 → Fin 1
s₄₅ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 86: 路径 (6, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ86 : Fin 3 → Fin 1
s₄₅ₗ86 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 87: 路径 (6, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ87 : Fin 1 → Fin 1
s₄₅ₗ87 = (λ { fzero → fzero })

--   叶 88: 路径 (6, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ88 : Fin 1 → Fin 1
s₄₅ₗ88 = (λ { fzero → fzero })

--   叶 89: 路径 (6, 5, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ89 : Fin 3 → Fin 1
s₄₅ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (6, 5, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ90 : Fin 3 → Fin 1
s₄₅ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 91: 路径 (6, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ91 : Fin 3 → Fin 1
s₄₅ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 92: 路径 (6, 5, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ92 : Fin 3 → Fin 1
s₄₅ₗ92 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 93: 路径 (6, 5, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ93 : Fin 1 → Fin 1
s₄₅ₗ93 = (λ { fzero → fzero })

--   叶 94: 路径 (6, 5, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ94 : Fin 1 → Fin 1
s₄₅ₗ94 = (λ { fzero → fzero })

--   叶 95: 路径 (6, 5, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ95 : Fin 3 → Fin 1
s₄₅ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (6, 5, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ96 : Fin 3 → Fin 1
s₄₅ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 97: 路径 (6, 5, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ97 : Fin 3 → Fin 1
s₄₅ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 98: 路径 (6, 5, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ98 : Fin 3 → Fin 1
s₄₅ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 99: 路径 (6, 5, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ99 : Fin 3 → Fin 1
s₄₅ₗ99 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 100: 路径 (6, 5, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ100 : Fin 1 → Fin 1
s₄₅ₗ100 = (λ { fzero → fzero })

--   叶 101: 路径 (6, 5, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ101 : Fin 1 → Fin 1
s₄₅ₗ101 = (λ { fzero → fzero })

--   叶 102: 路径 (6, 5, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ102 : Fin 3 → Fin 1
s₄₅ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (6, 5, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ103 : Fin 3 → Fin 1
s₄₅ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 104: 路径 (6, 5, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ104 : Fin 3 → Fin 1
s₄₅ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (6, 5, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ105 : Fin 3 → Fin 1
s₄₅ₗ105 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 106: 路径 (6, 5, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ106 : Fin 1 → Fin 1
s₄₅ₗ106 = (λ { fzero → fzero })

--   叶 107: 路径 (6, 5, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ107 : Fin 1 → Fin 1
s₄₅ₗ107 = (λ { fzero → fzero })

--   叶 108: 路径 (6, 5, 5, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ108 : Fin 3 → Fin 1
s₄₅ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 109: 路径 (6, 5, 5, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ109 : Fin 3 → Fin 1
s₄₅ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 110: 路径 (6, 5, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ110 : Fin 3 → Fin 1
s₄₅ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 111: 路径 (6, 5, 5, 4, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ111 : Fin 3 → Fin 1
s₄₅ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 112: 路径 (6, 5, 5, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ112 : Fin 1 → Fin 1
s₄₅ₗ112 = (λ { fzero → fzero })

--   叶 113: 路径 (6, 5, 5, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ113 : Fin 1 → Fin 1
s₄₅ₗ113 = (λ { fzero → fzero })

--   叶 114: 路径 (6, 5, 5, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ114 : Fin 3 → Fin 1
s₄₅ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (6, 5, 5, 5), 选格 [1, 2, 3], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ115 : Fin 3 → Fin 1
s₄₅ₗ115 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 116: 路径 (6, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ116 : Fin 3 → Fin 1
s₄₅ₗ116 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 117: 路径 (6, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ117 : Fin 3 → Fin 1
s₄₅ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 118: 路径 (6, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ118 : Fin 3 → Fin 1
s₄₅ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 119: 路径 (6, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ119 : Fin 3 → Fin 1
s₄₅ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (6, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ120 : Fin 1 → Fin 1
s₄₅ₗ120 = (λ { fzero → fzero })

--   叶 121: 路径 (6, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ121 : Fin 1 → Fin 1
s₄₅ₗ121 = (λ { fzero → fzero })

--   叶 122: 路径 (6, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ122 : Fin 3 → Fin 1
s₄₅ₗ122 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 123: 路径 (6, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ123 : Fin 3 → Fin 1
s₄₅ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 124: 路径 (6, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ124 : Fin 3 → Fin 1
s₄₅ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 125: 路径 (6, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ125 : Fin 3 → Fin 1
s₄₅ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 126: 路径 (6, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ126 : Fin 1 → Fin 1
s₄₅ₗ126 = (λ { fzero → fzero })

--   叶 127: 路径 (6, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ127 : Fin 1 → Fin 1
s₄₅ₗ127 = (λ { fzero → fzero })

--   叶 128: 路径 (6, 6, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ128 : Fin 3 → Fin 1
s₄₅ₗ128 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 129: 路径 (6, 6, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ129 : Fin 3 → Fin 1
s₄₅ₗ129 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 130: 路径 (6, 6, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ130 : Fin 3 → Fin 1
s₄₅ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 131: 路径 (6, 6, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ131 : Fin 3 → Fin 1
s₄₅ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 132: 路径 (6, 6, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ132 : Fin 1 → Fin 1
s₄₅ₗ132 = (λ { fzero → fzero })

--   叶 133: 路径 (6, 6, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ133 : Fin 1 → Fin 1
s₄₅ₗ133 = (λ { fzero → fzero })

--   叶 134: 路径 (6, 6, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ134 : Fin 3 → Fin 1
s₄₅ₗ134 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 135: 路径 (6, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ135 : Fin 3 → Fin 1
s₄₅ₗ135 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 136: 路径 (6, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ136 : Fin 3 → Fin 1
s₄₅ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 137: 路径 (6, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ137 : Fin 3 → Fin 1
s₄₅ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 138: 路径 (6, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ138 : Fin 3 → Fin 1
s₄₅ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 139: 路径 (6, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ139 : Fin 1 → Fin 1
s₄₅ₗ139 = (λ { fzero → fzero })

--   叶 140: 路径 (6, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ140 : Fin 1 → Fin 1
s₄₅ₗ140 = (λ { fzero → fzero })

--   叶 141: 路径 (6, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ141 : Fin 3 → Fin 1
s₄₅ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 142: 路径 (6, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ142 : Fin 3 → Fin 1
s₄₅ₗ142 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 143: 路径 (6, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ143 : Fin 3 → Fin 1
s₄₅ₗ143 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 144: 路径 (6, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ144 : Fin 3 → Fin 1
s₄₅ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (6, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ145 : Fin 1 → Fin 1
s₄₅ₗ145 = (λ { fzero → fzero })

--   叶 146: 路径 (6, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ146 : Fin 1 → Fin 1
s₄₅ₗ146 = (λ { fzero → fzero })

--   叶 147: 路径 (6, 6, 5, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ147 : Fin 3 → Fin 1
s₄₅ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (6, 6, 5, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ148 : Fin 3 → Fin 1
s₄₅ₗ148 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 149: 路径 (6, 6, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ149 : Fin 3 → Fin 1
s₄₅ₗ149 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 150: 路径 (6, 6, 5, 4, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ150 : Fin 3 → Fin 1
s₄₅ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 151: 路径 (6, 6, 5, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ151 : Fin 1 → Fin 1
s₄₅ₗ151 = (λ { fzero → fzero })

--   叶 152: 路径 (6, 6, 5, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ152 : Fin 1 → Fin 1
s₄₅ₗ152 = (λ { fzero → fzero })

--   叶 153: 路径 (6, 6, 5, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ153 : Fin 3 → Fin 1
s₄₅ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 154: 路径 (6, 6, 5, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ154 : Fin 3 → Fin 1
s₄₅ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 155: 路径 (6, 6, 5, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ155 : Fin 3 → Fin 1
s₄₅ₗ155 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 156: 路径 (6, 6, 5, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ156 : Fin 3 → Fin 1
s₄₅ₗ156 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 157: 路径 (6, 6, 5, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ157 : Fin 3 → Fin 1
s₄₅ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 158: 路径 (6, 6, 5, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ158 : Fin 1 → Fin 1
s₄₅ₗ158 = (λ { fzero → fzero })

--   叶 159: 路径 (6, 6, 5, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ159 : Fin 1 → Fin 1
s₄₅ₗ159 = (λ { fzero → fzero })

--   叶 160: 路径 (6, 6, 5, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ160 : Fin 3 → Fin 1
s₄₅ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 161: 路径 (6, 6, 5, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ161 : Fin 3 → Fin 1
s₄₅ₗ161 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 162: 路径 (6, 6, 5, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ162 : Fin 3 → Fin 1
s₄₅ₗ162 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 163: 路径 (6, 6, 5, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ163 : Fin 3 → Fin 1
s₄₅ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 164: 路径 (6, 6, 5, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ164 : Fin 1 → Fin 1
s₄₅ₗ164 = (λ { fzero → fzero })

--   叶 165: 路径 (6, 6, 5, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ165 : Fin 1 → Fin 1
s₄₅ₗ165 = (λ { fzero → fzero })

--   叶 166: 路径 (6, 6, 5, 5, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ166 : Fin 3 → Fin 1
s₄₅ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 167: 路径 (6, 6, 5, 5, 4, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ167 : Fin 3 → Fin 1
s₄₅ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 168: 路径 (6, 6, 5, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ168 : Fin 3 → Fin 1
s₄₅ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 169: 路径 (6, 6, 5, 5, 4, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ169 : Fin 3 → Fin 1
s₄₅ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 170: 路径 (6, 6, 5, 5, 4, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ170 : Fin 1 → Fin 1
s₄₅ₗ170 = (λ { fzero → fzero })

--   叶 171: 路径 (6, 6, 5, 5, 4, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ171 : Fin 1 → Fin 1
s₄₅ₗ171 = (λ { fzero → fzero })

--   叶 172: 路径 (6, 6, 5, 5, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ172 : Fin 3 → Fin 1
s₄₅ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 173: 路径 (6, 6, 5, 5, 5), 选格 [2, 3, 4], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ173 : Fin 3 → Fin 1
s₄₅ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 174: 路径 (6, 6, 6), 选格 [0, 1, 2], 平面, 块 6; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ174 : Fin 3 → Fin 1
s₄₅ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₄₅k₀t₆ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (suc (suc (suc (suc (suc (suc (suc zero)))))))
sub₄₅k₀t₆ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ6 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ171 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ170 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ165 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ164 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ162 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ161 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ159 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ158 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ156 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ155 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ152 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ151 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ149 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ148 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ146 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ145 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ143 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ142 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ140 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ139 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ135 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ134 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ133 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ132 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ129 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ128 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ127 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ126 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ122 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ121 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ120 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ116 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ115 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ113 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ112 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ107 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ106 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ105 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ101 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ100 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ99 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ94 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ93 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ92 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ88 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ87 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ86 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ82 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ81 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ79 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ78 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ75 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ74 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ73 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ72 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ69 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ68 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ66 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ65 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ63 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ62 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ60 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ59 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 7: 路径 (7), 80 片叶子
--   叶 175: 路径 (7, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ175 : Fin 3 → Fin 1
s₄₅ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 176: 路径 (7, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ176 : Fin 3 → Fin 1
s₄₅ₗ176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 177: 路径 (7, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ177 : Fin 3 → Fin 1
s₄₅ₗ177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 178: 路径 (7, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ178 : Fin 3 → Fin 1
s₄₅ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 179: 路径 (7, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ179 : Fin 1 → Fin 1
s₄₅ₗ179 = (λ { fzero → fzero })

--   叶 180: 路径 (7, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ180 : Fin 1 → Fin 1
s₄₅ₗ180 = (λ { fzero → fzero })

--   叶 181: 路径 (7, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ181 : Fin 3 → Fin 1
s₄₅ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 182: 路径 (7, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ182 : Fin 3 → Fin 1
s₄₅ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (7, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ183 : Fin 3 → Fin 1
s₄₅ₗ183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 184: 路径 (7, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ184 : Fin 3 → Fin 1
s₄₅ₗ184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 185: 路径 (7, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ185 : Fin 1 → Fin 1
s₄₅ₗ185 = (λ { fzero → fzero })

--   叶 186: 路径 (7, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ186 : Fin 1 → Fin 1
s₄₅ₗ186 = (λ { fzero → fzero })

--   叶 187: 路径 (7, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ187 : Fin 3 → Fin 1
s₄₅ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (7, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ188 : Fin 3 → Fin 1
s₄₅ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 189: 路径 (7, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ189 : Fin 3 → Fin 1
s₄₅ₗ189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 190: 路径 (7, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ190 : Fin 3 → Fin 1
s₄₅ₗ190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 191: 路径 (7, 4, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ191 : Fin 1 → Fin 1
s₄₅ₗ191 = (λ { fzero → fzero })

--   叶 192: 路径 (7, 4, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ192 : Fin 1 → Fin 1
s₄₅ₗ192 = (λ { fzero → fzero })

--   叶 193: 路径 (7, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ193 : Fin 3 → Fin 1
s₄₅ₗ193 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 194: 路径 (7, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ194 : Fin 3 → Fin 1
s₄₅ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (7, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ195 : Fin 3 → Fin 1
s₄₅ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 196: 路径 (7, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ196 : Fin 3 → Fin 1
s₄₅ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 197: 路径 (7, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ197 : Fin 3 → Fin 1
s₄₅ₗ197 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 198: 路径 (7, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ198 : Fin 1 → Fin 1
s₄₅ₗ198 = (λ { fzero → fzero })

--   叶 199: 路径 (7, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ199 : Fin 1 → Fin 1
s₄₅ₗ199 = (λ { fzero → fzero })

--   叶 200: 路径 (7, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ200 : Fin 3 → Fin 1
s₄₅ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 201: 路径 (7, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ201 : Fin 3 → Fin 1
s₄₅ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (7, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ202 : Fin 3 → Fin 1
s₄₅ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 203: 路径 (7, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ203 : Fin 3 → Fin 1
s₄₅ₗ203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 204: 路径 (7, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ204 : Fin 1 → Fin 1
s₄₅ₗ204 = (λ { fzero → fzero })

--   叶 205: 路径 (7, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ205 : Fin 1 → Fin 1
s₄₅ₗ205 = (λ { fzero → fzero })

--   叶 206: 路径 (7, 5, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ206 : Fin 3 → Fin 1
s₄₅ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 207: 路径 (7, 5, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ207 : Fin 3 → Fin 1
s₄₅ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 208: 路径 (7, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ208 : Fin 3 → Fin 1
s₄₅ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 209: 路径 (7, 5, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ209 : Fin 3 → Fin 1
s₄₅ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 210: 路径 (7, 5, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ210 : Fin 1 → Fin 1
s₄₅ₗ210 = (λ { fzero → fzero })

--   叶 211: 路径 (7, 5, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ211 : Fin 1 → Fin 1
s₄₅ₗ211 = (λ { fzero → fzero })

--   叶 212: 路径 (7, 5, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ212 : Fin 3 → Fin 1
s₄₅ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 213: 路径 (7, 5, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ213 : Fin 1 → Fin 3 → Trit
A₄₅ₗ213 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ213 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ213 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ213 fzero fzero = refl
orth₄₅ₗ213 fzero (fsuc fzero) = refl
orth₄₅ₗ213 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ213 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ213 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ213 = line-bound≡ B₄₅ A₄₅ₗ213 9 refl

--   叶 214: 路径 (7, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ214 : Fin 3 → Fin 1
s₄₅ₗ214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 215: 路径 (7, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ215 : Fin 3 → Fin 1
s₄₅ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 216: 路径 (7, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ216 : Fin 3 → Fin 1
s₄₅ₗ216 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 217: 路径 (7, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ217 : Fin 3 → Fin 1
s₄₅ₗ217 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 218: 路径 (7, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ218 : Fin 1 → Fin 1
s₄₅ₗ218 = (λ { fzero → fzero })

--   叶 219: 路径 (7, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ219 : Fin 1 → Fin 1
s₄₅ₗ219 = (λ { fzero → fzero })

--   叶 220: 路径 (7, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ220 : Fin 3 → Fin 1
s₄₅ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 221: 路径 (7, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ221 : Fin 3 → Fin 1
s₄₅ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 222: 路径 (7, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ222 : Fin 3 → Fin 1
s₄₅ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 223: 路径 (7, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ223 : Fin 3 → Fin 1
s₄₅ₗ223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 224: 路径 (7, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ224 : Fin 1 → Fin 1
s₄₅ₗ224 = (λ { fzero → fzero })

--   叶 225: 路径 (7, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ225 : Fin 1 → Fin 1
s₄₅ₗ225 = (λ { fzero → fzero })

--   叶 226: 路径 (7, 6, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ226 : Fin 3 → Fin 1
s₄₅ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 227: 路径 (7, 6, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ227 : Fin 3 → Fin 1
s₄₅ₗ227 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 228: 路径 (7, 6, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ228 : Fin 3 → Fin 1
s₄₅ₗ228 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 229: 路径 (7, 6, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ229 : Fin 3 → Fin 1
s₄₅ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 230: 路径 (7, 6, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ230 : Fin 1 → Fin 1
s₄₅ₗ230 = (λ { fzero → fzero })

--   叶 231: 路径 (7, 6, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ231 : Fin 1 → Fin 1
s₄₅ₗ231 = (λ { fzero → fzero })

--   叶 232: 路径 (7, 6, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ232 : Fin 3 → Fin 1
s₄₅ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 233: 路径 (7, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ233 : Fin 3 → Fin 1
s₄₅ₗ233 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 234: 路径 (7, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ234 : Fin 3 → Fin 1
s₄₅ₗ234 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 235: 路径 (7, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ235 : Fin 3 → Fin 1
s₄₅ₗ235 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 236: 路径 (7, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ236 : Fin 3 → Fin 1
s₄₅ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 237: 路径 (7, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ237 : Fin 1 → Fin 1
s₄₅ₗ237 = (λ { fzero → fzero })

--   叶 238: 路径 (7, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ238 : Fin 1 → Fin 1
s₄₅ₗ238 = (λ { fzero → fzero })

--   叶 239: 路径 (7, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ239 : Fin 3 → Fin 1
s₄₅ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 240: 路径 (7, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ240 : Fin 3 → Fin 1
s₄₅ₗ240 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 241: 路径 (7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ241 : Fin 3 → Fin 1
s₄₅ₗ241 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 242: 路径 (7, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ242 : Fin 3 → Fin 1
s₄₅ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 243: 路径 (7, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ243 : Fin 1 → Fin 1
s₄₅ₗ243 = (λ { fzero → fzero })

--   叶 244: 路径 (7, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ244 : Fin 1 → Fin 1
s₄₅ₗ244 = (λ { fzero → fzero })

--   叶 245: 路径 (7, 6, 5, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ245 : Fin 3 → Fin 1
s₄₅ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 246: 路径 (7, 6, 5, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ246 : Fin 3 → Fin 1
s₄₅ₗ246 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 247: 路径 (7, 6, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ247 : Fin 3 → Fin 1
s₄₅ₗ247 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 248: 路径 (7, 6, 5, 4, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ248 : Fin 3 → Fin 1
s₄₅ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 249: 路径 (7, 6, 5, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ249 : Fin 1 → Fin 1
s₄₅ₗ249 = (λ { fzero → fzero })

--   叶 250: 路径 (7, 6, 5, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ250 : Fin 1 → Fin 1
s₄₅ₗ250 = (λ { fzero → fzero })

--   叶 251: 路径 (7, 6, 5, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ251 : Fin 3 → Fin 1
s₄₅ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 252: 路径 (7, 6, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ252 : Fin 1 → Fin 3 → Trit
A₄₅ₗ252 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ252 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ252 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ252 fzero fzero = refl
orth₄₅ₗ252 fzero (fsuc fzero) = refl
orth₄₅ₗ252 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ252 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ252 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ252 = line-bound≡ B₄₅ A₄₅ₗ252 9 refl

--   叶 253: 路径 (7, 6, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ253 : Fin 1 → Fin 3 → Trit
A₄₅ₗ253 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ253 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ253 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ253 fzero fzero = refl
orth₄₅ₗ253 fzero (fsuc fzero) = refl
orth₄₅ₗ253 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ253 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ253 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ253 = line-bound≡ B₄₅ A₄₅ₗ253 9 refl

--   叶 254: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ254 : Fin 2 → Fin 1
s₄₅ₗ254 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₄₅k₀t₇ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
sub₄₅k₀t₇ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ254 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ253 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ253 9 hyp₄₅ₗ253 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ252 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ252 9 hyp₄₅ₗ252 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ250 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ249 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ247 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ246 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ244 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ243 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ241 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ240 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ238 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ237 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ235 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ234 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ233 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ231 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ230 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ228 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ227 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ225 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ224 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ219 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ218 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ217 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ216 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ213 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ213 9 hyp₄₅ₗ213 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ211 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ210 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ205 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ204 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ199 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ198 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ197 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ193 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ192 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ191 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ186 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ185 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ180 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ179 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 8: 路径 (8), 138 片叶子
--   叶 255: 路径 (8, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ255 : Fin 3 → Fin 1
s₄₅ₗ255 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 256: 路径 (8, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ256 : Fin 3 → Fin 1
s₄₅ₗ256 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 257: 路径 (8, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ257 : Fin 3 → Fin 1
s₄₅ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 258: 路径 (8, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ258 : Fin 3 → Fin 1
s₄₅ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 259: 路径 (8, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ259 : Fin 1 → Fin 1
s₄₅ₗ259 = (λ { fzero → fzero })

--   叶 260: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ260 : Fin 1 → Fin 1
s₄₅ₗ260 = (λ { fzero → fzero })

--   叶 261: 路径 (8, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ261 : Fin 3 → Fin 1
s₄₅ₗ261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 262: 路径 (8, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ262 : Fin 3 → Fin 1
s₄₅ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 263: 路径 (8, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ263 : Fin 3 → Fin 1
s₄₅ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 264: 路径 (8, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ264 : Fin 3 → Fin 1
s₄₅ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 265: 路径 (8, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ265 : Fin 1 → Fin 1
s₄₅ₗ265 = (λ { fzero → fzero })

--   叶 266: 路径 (8, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ266 : Fin 1 → Fin 1
s₄₅ₗ266 = (λ { fzero → fzero })

--   叶 267: 路径 (8, 4, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ267 : Fin 1 → Fin 3 → Trit
A₄₅ₗ267 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ267 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ267 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ267 fzero fzero = refl
orth₄₅ₗ267 fzero (fsuc fzero) = refl
orth₄₅ₗ267 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ267 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ267 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ267 = line-bound≡ B₄₅ A₄₅ₗ267 9 refl

--   叶 268: 路径 (8, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ268 : Fin 3 → Fin 1
s₄₅ₗ268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 269: 路径 (8, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ269 : Fin 3 → Fin 1
s₄₅ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 270: 路径 (8, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ270 : Fin 3 → Fin 1
s₄₅ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 271: 路径 (8, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ271 : Fin 3 → Fin 1
s₄₅ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 272: 路径 (8, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ272 : Fin 1 → Fin 1
s₄₅ₗ272 = (λ { fzero → fzero })

--   叶 273: 路径 (8, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ273 : Fin 1 → Fin 1
s₄₅ₗ273 = (λ { fzero → fzero })

--   叶 274: 路径 (8, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ274 : Fin 3 → Fin 1
s₄₅ₗ274 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 275: 路径 (8, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ275 : Fin 3 → Fin 1
s₄₅ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 276: 路径 (8, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ276 : Fin 3 → Fin 1
s₄₅ₗ276 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 277: 路径 (8, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ277 : Fin 3 → Fin 1
s₄₅ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 278: 路径 (8, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ278 : Fin 1 → Fin 1
s₄₅ₗ278 = (λ { fzero → fzero })

--   叶 279: 路径 (8, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ279 : Fin 1 → Fin 1
s₄₅ₗ279 = (λ { fzero → fzero })

--   叶 280: 路径 (8, 5, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ280 : Fin 1 → Fin 3 → Trit
A₄₅ₗ280 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ280 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ280 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ280 fzero fzero = refl
orth₄₅ₗ280 fzero (fsuc fzero) = refl
orth₄₅ₗ280 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ280 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ280 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ280 = line-bound≡ B₄₅ A₄₅ₗ280 9 refl

--   叶 281: 路径 (8, 5, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ281 : Fin 3 → Fin 1
s₄₅ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 282: 路径 (8, 5, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ282 : Fin 3 → Fin 1
s₄₅ₗ282 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 283: 路径 (8, 5, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ283 : Fin 3 → Fin 1
s₄₅ₗ283 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 284: 路径 (8, 5, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ284 : Fin 3 → Fin 1
s₄₅ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 285: 路径 (8, 5, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ285 : Fin 1 → Fin 1
s₄₅ₗ285 = (λ { fzero → fzero })

--   叶 286: 路径 (8, 5, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ286 : Fin 1 → Fin 1
s₄₅ₗ286 = (λ { fzero → fzero })

--   叶 287: 路径 (8, 5, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ287 : Fin 3 → Fin 1
s₄₅ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 288: 路径 (8, 5, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ288 : Fin 3 → Fin 1
s₄₅ₗ288 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 289: 路径 (8, 5, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ289 : Fin 3 → Fin 1
s₄₅ₗ289 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 290: 路径 (8, 5, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ290 : Fin 3 → Fin 1
s₄₅ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 291: 路径 (8, 5, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ291 : Fin 1 → Fin 1
s₄₅ₗ291 = (λ { fzero → fzero })

--   叶 292: 路径 (8, 5, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ292 : Fin 1 → Fin 1
s₄₅ₗ292 = (λ { fzero → fzero })

--   叶 293: 路径 (8, 5, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ293 : Fin 1 → Fin 3 → Trit
A₄₅ₗ293 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ293 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ293 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ293 fzero fzero = refl
orth₄₅ₗ293 fzero (fsuc fzero) = refl
orth₄₅ₗ293 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ293 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ293 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ293 = line-bound≡ B₄₅ A₄₅ₗ293 9 refl

--   叶 294: 路径 (8, 5, 5, 5), 选格 [1, 2, 3], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ294 : Fin 3 → Fin 1
s₄₅ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 295: 路径 (8, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ295 : Fin 3 → Fin 1
s₄₅ₗ295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 296: 路径 (8, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ296 : Fin 3 → Fin 1
s₄₅ₗ296 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 297: 路径 (8, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ297 : Fin 3 → Fin 1
s₄₅ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 298: 路径 (8, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ298 : Fin 3 → Fin 1
s₄₅ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 299: 路径 (8, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ299 : Fin 1 → Fin 1
s₄₅ₗ299 = (λ { fzero → fzero })

--   叶 300: 路径 (8, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ300 : Fin 1 → Fin 1
s₄₅ₗ300 = (λ { fzero → fzero })

--   叶 301: 路径 (8, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ301 : Fin 3 → Fin 1
s₄₅ₗ301 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 302: 路径 (8, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ302 : Fin 3 → Fin 1
s₄₅ₗ302 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 303: 路径 (8, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ303 : Fin 3 → Fin 1
s₄₅ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 304: 路径 (8, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ304 : Fin 3 → Fin 1
s₄₅ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 305: 路径 (8, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ305 : Fin 1 → Fin 1
s₄₅ₗ305 = (λ { fzero → fzero })

--   叶 306: 路径 (8, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ306 : Fin 1 → Fin 1
s₄₅ₗ306 = (λ { fzero → fzero })

--   叶 307: 路径 (8, 6, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ307 : Fin 1 → Fin 3 → Trit
A₄₅ₗ307 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ307 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ307 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ307 fzero fzero = refl
orth₄₅ₗ307 fzero (fsuc fzero) = refl
orth₄₅ₗ307 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ307 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ307 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ307 = line-bound≡ B₄₅ A₄₅ₗ307 9 refl

--   叶 308: 路径 (8, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ308 : Fin 3 → Fin 1
s₄₅ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 309: 路径 (8, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ309 : Fin 3 → Fin 1
s₄₅ₗ309 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 310: 路径 (8, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ310 : Fin 3 → Fin 1
s₄₅ₗ310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 311: 路径 (8, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ311 : Fin 3 → Fin 1
s₄₅ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 312: 路径 (8, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ312 : Fin 1 → Fin 1
s₄₅ₗ312 = (λ { fzero → fzero })

--   叶 313: 路径 (8, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ313 : Fin 1 → Fin 1
s₄₅ₗ313 = (λ { fzero → fzero })

--   叶 314: 路径 (8, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ314 : Fin 3 → Fin 1
s₄₅ₗ314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 315: 路径 (8, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ315 : Fin 3 → Fin 1
s₄₅ₗ315 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 316: 路径 (8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ316 : Fin 3 → Fin 1
s₄₅ₗ316 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 317: 路径 (8, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ317 : Fin 3 → Fin 1
s₄₅ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 318: 路径 (8, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ318 : Fin 1 → Fin 1
s₄₅ₗ318 = (λ { fzero → fzero })

--   叶 319: 路径 (8, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ319 : Fin 1 → Fin 1
s₄₅ₗ319 = (λ { fzero → fzero })

--   叶 320: 路径 (8, 6, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ320 : Fin 1 → Fin 3 → Trit
A₄₅ₗ320 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ320 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ320 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ320 fzero fzero = refl
orth₄₅ₗ320 fzero (fsuc fzero) = refl
orth₄₅ₗ320 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ320 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ320 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ320 = line-bound≡ B₄₅ A₄₅ₗ320 9 refl

--   叶 321: 路径 (8, 6, 5, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ321 : Fin 3 → Fin 1
s₄₅ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 322: 路径 (8, 6, 5, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ322 : Fin 3 → Fin 1
s₄₅ₗ322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 323: 路径 (8, 6, 5, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ323 : Fin 3 → Fin 1
s₄₅ₗ323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 324: 路径 (8, 6, 5, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ324 : Fin 3 → Fin 1
s₄₅ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 325: 路径 (8, 6, 5, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ325 : Fin 1 → Fin 1
s₄₅ₗ325 = (λ { fzero → fzero })

--   叶 326: 路径 (8, 6, 5, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ326 : Fin 1 → Fin 1
s₄₅ₗ326 = (λ { fzero → fzero })

--   叶 327: 路径 (8, 6, 5, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ327 : Fin 3 → Fin 1
s₄₅ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 328: 路径 (8, 6, 5, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ328 : Fin 3 → Fin 1
s₄₅ₗ328 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 329: 路径 (8, 6, 5, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ329 : Fin 3 → Fin 1
s₄₅ₗ329 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 330: 路径 (8, 6, 5, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ330 : Fin 3 → Fin 1
s₄₅ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 331: 路径 (8, 6, 5, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ331 : Fin 1 → Fin 1
s₄₅ₗ331 = (λ { fzero → fzero })

--   叶 332: 路径 (8, 6, 5, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ332 : Fin 1 → Fin 1
s₄₅ₗ332 = (λ { fzero → fzero })

--   叶 333: 路径 (8, 6, 5, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ333 : Fin 1 → Fin 3 → Trit
A₄₅ₗ333 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ333 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ333 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ333 fzero fzero = refl
orth₄₅ₗ333 fzero (fsuc fzero) = refl
orth₄₅ₗ333 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ333 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ333 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ333 = line-bound≡ B₄₅ A₄₅ₗ333 9 refl

--   叶 334: 路径 (8, 6, 5, 5, 5), 选格 [2, 3, 4], 平面, 块 5; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ334 : Fin 3 → Fin 1
s₄₅ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 335: 路径 (8, 6, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ335 : Fin 1 → Fin 3 → Trit
A₄₅ₗ335 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ335 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ335 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ335 fzero fzero = refl
orth₄₅ₗ335 fzero (fsuc fzero) = refl
orth₄₅ₗ335 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ335 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ335 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ335 = line-bound≡ B₄₅ A₄₅ₗ335 9 refl

--   叶 336: 路径 (8, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ336 : Fin 3 → Fin 1
s₄₅ₗ336 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 337: 路径 (8, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ337 : Fin 3 → Fin 1
s₄₅ₗ337 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 338: 路径 (8, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ338 : Fin 3 → Fin 1
s₄₅ₗ338 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 339: 路径 (8, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ339 : Fin 3 → Fin 1
s₄₅ₗ339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 340: 路径 (8, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ340 : Fin 1 → Fin 1
s₄₅ₗ340 = (λ { fzero → fzero })

--   叶 341: 路径 (8, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ341 : Fin 1 → Fin 1
s₄₅ₗ341 = (λ { fzero → fzero })

--   叶 342: 路径 (8, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ342 : Fin 3 → Fin 1
s₄₅ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 343: 路径 (8, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ343 : Fin 3 → Fin 1
s₄₅ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 344: 路径 (8, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ344 : Fin 3 → Fin 1
s₄₅ₗ344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 345: 路径 (8, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ345 : Fin 3 → Fin 1
s₄₅ₗ345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 346: 路径 (8, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ346 : Fin 1 → Fin 1
s₄₅ₗ346 = (λ { fzero → fzero })

--   叶 347: 路径 (8, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ347 : Fin 1 → Fin 1
s₄₅ₗ347 = (λ { fzero → fzero })

--   叶 348: 路径 (8, 7, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ348 : Fin 1 → Fin 3 → Trit
A₄₅ₗ348 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ348 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ348 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ348 fzero fzero = refl
orth₄₅ₗ348 fzero (fsuc fzero) = refl
orth₄₅ₗ348 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ348 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ348 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ348 = line-bound≡ B₄₅ A₄₅ₗ348 9 refl

--   叶 349: 路径 (8, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ349 : Fin 3 → Fin 1
s₄₅ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 350: 路径 (8, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ350 : Fin 3 → Fin 1
s₄₅ₗ350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 351: 路径 (8, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ351 : Fin 3 → Fin 1
s₄₅ₗ351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 352: 路径 (8, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ352 : Fin 3 → Fin 1
s₄₅ₗ352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 353: 路径 (8, 7, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ353 : Fin 1 → Fin 1
s₄₅ₗ353 = (λ { fzero → fzero })

--   叶 354: 路径 (8, 7, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ354 : Fin 1 → Fin 1
s₄₅ₗ354 = (λ { fzero → fzero })

--   叶 355: 路径 (8, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ355 : Fin 3 → Fin 1
s₄₅ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 356: 路径 (8, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ356 : Fin 3 → Fin 1
s₄₅ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 357: 路径 (8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ357 : Fin 3 → Fin 1
s₄₅ₗ357 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 358: 路径 (8, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ358 : Fin 3 → Fin 1
s₄₅ₗ358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 359: 路径 (8, 7, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ359 : Fin 1 → Fin 1
s₄₅ₗ359 = (λ { fzero → fzero })

--   叶 360: 路径 (8, 7, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ360 : Fin 1 → Fin 1
s₄₅ₗ360 = (λ { fzero → fzero })

--   叶 361: 路径 (8, 7, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ361 : Fin 1 → Fin 3 → Trit
A₄₅ₗ361 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ361 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ361 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ361 fzero fzero = refl
orth₄₅ₗ361 fzero (fsuc fzero) = refl
orth₄₅ₗ361 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ361 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ361 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ361 = line-bound≡ B₄₅ A₄₅ₗ361 9 refl

--   叶 362: 路径 (8, 7, 5, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ362 : Fin 1 → Fin 3 → Trit
A₄₅ₗ362 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ362 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ362 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ362 fzero fzero = refl
orth₄₅ₗ362 fzero (fsuc fzero) = refl
orth₄₅ₗ362 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ362 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ362 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ362 = line-bound≡ B₄₅ A₄₅ₗ362 9 refl

--   叶 363: 路径 (8, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ363 : Fin 3 → Fin 1
s₄₅ₗ363 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 364: 路径 (8, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ364 : Fin 3 → Fin 1
s₄₅ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 365: 路径 (8, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ365 : Fin 3 → Fin 1
s₄₅ₗ365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 366: 路径 (8, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ366 : Fin 3 → Fin 1
s₄₅ₗ366 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 367: 路径 (8, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ367 : Fin 1 → Fin 1
s₄₅ₗ367 = (λ { fzero → fzero })

--   叶 368: 路径 (8, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ368 : Fin 1 → Fin 1
s₄₅ₗ368 = (λ { fzero → fzero })

--   叶 369: 路径 (8, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ369 : Fin 3 → Fin 1
s₄₅ₗ369 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 370: 路径 (8, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ370 : Fin 3 → Fin 1
s₄₅ₗ370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 371: 路径 (8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ371 : Fin 3 → Fin 1
s₄₅ₗ371 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 372: 路径 (8, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ372 : Fin 3 → Fin 1
s₄₅ₗ372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 373: 路径 (8, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ373 : Fin 1 → Fin 1
s₄₅ₗ373 = (λ { fzero → fzero })

--   叶 374: 路径 (8, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ374 : Fin 1 → Fin 1
s₄₅ₗ374 = (λ { fzero → fzero })

--   叶 375: 路径 (8, 7, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ375 : Fin 1 → Fin 3 → Trit
A₄₅ₗ375 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ375 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ375 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ375 fzero fzero = refl
orth₄₅ₗ375 fzero (fsuc fzero) = refl
orth₄₅ₗ375 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ375 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ375 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ375 = line-bound≡ B₄₅ A₄₅ₗ375 9 refl

--   叶 376: 路径 (8, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ376 : Fin 3 → Fin 1
s₄₅ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 377: 路径 (8, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ377 : Fin 3 → Fin 1
s₄₅ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 378: 路径 (8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ378 : Fin 3 → Fin 1
s₄₅ₗ378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 379: 路径 (8, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ379 : Fin 3 → Fin 1
s₄₅ₗ379 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 380: 路径 (8, 7, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ380 : Fin 1 → Fin 1
s₄₅ₗ380 = (λ { fzero → fzero })

--   叶 381: 路径 (8, 7, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ381 : Fin 1 → Fin 1
s₄₅ₗ381 = (λ { fzero → fzero })

--   叶 382: 路径 (8, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ382 : Fin 3 → Fin 1
s₄₅ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 383: 路径 (8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ383 : Fin 3 → Fin 1
s₄₅ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 384: 路径 (8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ384 : Fin 3 → Fin 1
s₄₅ₗ384 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 385: 路径 (8, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ385 : Fin 3 → Fin 1
s₄₅ₗ385 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 386: 路径 (8, 7, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ386 : Fin 1 → Fin 1
s₄₅ₗ386 = (λ { fzero → fzero })

--   叶 387: 路径 (8, 7, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ387 : Fin 1 → Fin 1
s₄₅ₗ387 = (λ { fzero → fzero })

--   叶 388: 路径 (8, 7, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ388 : Fin 1 → Fin 3 → Trit
A₄₅ₗ388 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ388 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ388 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ388 fzero fzero = refl
orth₄₅ₗ388 fzero (fsuc fzero) = refl
orth₄₅ₗ388 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ388 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ388 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ388 = line-bound≡ B₄₅ A₄₅ₗ388 9 refl

--   叶 389: 路径 (8, 7, 6, 5, 5), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ389 : Fin 1 → Fin 3 → Trit
A₄₅ₗ389 fzero = vec₃ T₁ T₂ T₁
orth₄₅ₗ389 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ389 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ389 fzero fzero = refl
orth₄₅ₗ389 fzero (fsuc fzero) = refl
orth₄₅ₗ389 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ389 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ389 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ389 = line-bound≡ B₄₅ A₄₅ₗ389 9 refl

--   叶 390: 路径 (8, 7, 6, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ390 : Fin 1 → Fin 3 → Trit
A₄₅ₗ390 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ390 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ390 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ390 fzero fzero = refl
orth₄₅ₗ390 fzero (fsuc fzero) = refl
orth₄₅ₗ390 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ390 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ390 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ390 = line-bound≡ B₄₅ A₄₅ₗ390 9 refl

--   叶 391: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ391 : Fin 2 → Fin 1
s₄₅ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 392: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ392 : Fin 2 → Fin 1
s₄₅ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₄₅k₀t₈ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
sub₄₅k₀t₈ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ390 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ390 9 hyp₄₅ₗ390 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ389 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ389 9 hyp₄₅ₗ389 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ388 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ388 9 hyp₄₅ₗ388 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ387 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ386 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ385 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ384 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ381 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ380 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ379 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ375 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ375 9 hyp₄₅ₗ375 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ374 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ373 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ371 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ369 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ368 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ367 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ366 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ363 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ362 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ362 9 hyp₄₅ₗ362 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ361 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ361 9 hyp₄₅ₗ361 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ360 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ359 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ357 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ354 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ353 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ348 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ348 9 hyp₄₅ₗ348 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ347 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ346 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ341 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ340 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ338 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ337 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ336 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ335 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ335 9 hyp₄₅ₗ335 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ333 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ333 9 hyp₄₅ₗ333 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ332 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ331 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ329 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ328 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ326 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ325 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ320 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ320 9 hyp₄₅ₗ320 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ319 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ318 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ316 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ315 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ313 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ312 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ309 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ307 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ307 9 hyp₄₅ₗ307 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ306 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ305 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ302 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ301 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ300 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ299 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ296 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ5 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ293 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ293 9 hyp₄₅ₗ293 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ292 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ291 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ289 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ288 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ286 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ285 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ283 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ282 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ280 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ280 9 hyp₄₅ₗ280 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ279 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ278 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ276 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ274 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ273 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ272 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ267 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ267 9 hyp₄₅ₗ267 ≤-refl
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ266 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ265 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ260 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ259 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ256 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ255 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 9: 路径 (9), 251 片叶子
--   叶 393: 路径 (9, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ393 : Fin 3 → Fin 1
s₄₅ₗ393 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 394: 路径 (9, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ394 : Fin 3 → Fin 1
s₄₅ₗ394 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 395: 路径 (9, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ395 : Fin 3 → Fin 1
s₄₅ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 396: 路径 (9, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ396 : Fin 3 → Fin 1
s₄₅ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 397: 路径 (9, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ397 : Fin 1 → Fin 1
s₄₅ₗ397 = (λ { fzero → fzero })

--   叶 398: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ398 : Fin 1 → Fin 1
s₄₅ₗ398 = (λ { fzero → fzero })

--   叶 399: 路径 (9, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ399 : Fin 3 → Fin 1
s₄₅ₗ399 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 400: 路径 (9, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ400 : Fin 3 → Fin 1
s₄₅ₗ400 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 401: 路径 (9, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ401 : Fin 3 → Fin 1
s₄₅ₗ401 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 402: 路径 (9, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ402 : Fin 3 → Fin 1
s₄₅ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 403: 路径 (9, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ403 : Fin 1 → Fin 1
s₄₅ₗ403 = (λ { fzero → fzero })

--   叶 404: 路径 (9, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ404 : Fin 1 → Fin 1
s₄₅ₗ404 = (λ { fzero → fzero })

--   叶 405: 路径 (9, 4, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ405 : Fin 1 → Fin 3 → Trit
A₄₅ₗ405 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ405 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ405 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ405 fzero fzero = refl
orth₄₅ₗ405 fzero (fsuc fzero) = refl
orth₄₅ₗ405 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ405 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ405 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ405 = line-bound≡ B₄₅ A₄₅ₗ405 9 refl

--   叶 406: 路径 (9, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ406 : Fin 3 → Fin 1
s₄₅ₗ406 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 407: 路径 (9, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ407 : Fin 3 → Fin 1
s₄₅ₗ407 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 408: 路径 (9, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ408 : Fin 3 → Fin 1
s₄₅ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 409: 路径 (9, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ409 : Fin 3 → Fin 1
s₄₅ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 410: 路径 (9, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ410 : Fin 1 → Fin 1
s₄₅ₗ410 = (λ { fzero → fzero })

--   叶 411: 路径 (9, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ411 : Fin 1 → Fin 1
s₄₅ₗ411 = (λ { fzero → fzero })

--   叶 412: 路径 (9, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ412 : Fin 3 → Fin 1
s₄₅ₗ412 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 413: 路径 (9, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ413 : Fin 3 → Fin 1
s₄₅ₗ413 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 414: 路径 (9, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ414 : Fin 3 → Fin 1
s₄₅ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 415: 路径 (9, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ415 : Fin 3 → Fin 1
s₄₅ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 416: 路径 (9, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ416 : Fin 1 → Fin 1
s₄₅ₗ416 = (λ { fzero → fzero })

--   叶 417: 路径 (9, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ417 : Fin 1 → Fin 1
s₄₅ₗ417 = (λ { fzero → fzero })

--   叶 418: 路径 (9, 5, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ418 : Fin 1 → Fin 3 → Trit
A₄₅ₗ418 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ418 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ418 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ418 fzero fzero = refl
orth₄₅ₗ418 fzero (fsuc fzero) = refl
orth₄₅ₗ418 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ418 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ418 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ418 = line-bound≡ B₄₅ A₄₅ₗ418 9 refl

--   叶 419: 路径 (9, 5, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ419 : Fin 1 → Fin 3 → Trit
A₄₅ₗ419 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ419 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ419 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ419 fzero fzero = refl
orth₄₅ₗ419 fzero (fsuc fzero) = refl
orth₄₅ₗ419 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ419 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ419 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ419 = line-bound≡ B₄₅ A₄₅ₗ419 9 refl

--   叶 420: 路径 (9, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ420 : Fin 3 → Fin 1
s₄₅ₗ420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 421: 路径 (9, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ421 : Fin 3 → Fin 1
s₄₅ₗ421 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 422: 路径 (9, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ422 : Fin 3 → Fin 1
s₄₅ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (9, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ423 : Fin 3 → Fin 1
s₄₅ₗ423 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 424: 路径 (9, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ424 : Fin 1 → Fin 1
s₄₅ₗ424 = (λ { fzero → fzero })

--   叶 425: 路径 (9, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ425 : Fin 1 → Fin 1
s₄₅ₗ425 = (λ { fzero → fzero })

--   叶 426: 路径 (9, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ426 : Fin 3 → Fin 1
s₄₅ₗ426 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 427: 路径 (9, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ427 : Fin 3 → Fin 1
s₄₅ₗ427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 428: 路径 (9, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ428 : Fin 3 → Fin 1
s₄₅ₗ428 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 429: 路径 (9, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ429 : Fin 3 → Fin 1
s₄₅ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (9, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ430 : Fin 1 → Fin 1
s₄₅ₗ430 = (λ { fzero → fzero })

--   叶 431: 路径 (9, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ431 : Fin 1 → Fin 1
s₄₅ₗ431 = (λ { fzero → fzero })

--   叶 432: 路径 (9, 6, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ432 : Fin 1 → Fin 3 → Trit
A₄₅ₗ432 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ432 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ432 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ432 fzero fzero = refl
orth₄₅ₗ432 fzero (fsuc fzero) = refl
orth₄₅ₗ432 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ432 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ432 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ432 = line-bound≡ B₄₅ A₄₅ₗ432 9 refl

--   叶 433: 路径 (9, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ433 : Fin 3 → Fin 1
s₄₅ₗ433 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 434: 路径 (9, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ434 : Fin 3 → Fin 1
s₄₅ₗ434 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 435: 路径 (9, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ435 : Fin 3 → Fin 1
s₄₅ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 436: 路径 (9, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ436 : Fin 3 → Fin 1
s₄₅ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 437: 路径 (9, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ437 : Fin 1 → Fin 1
s₄₅ₗ437 = (λ { fzero → fzero })

--   叶 438: 路径 (9, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ438 : Fin 1 → Fin 1
s₄₅ₗ438 = (λ { fzero → fzero })

--   叶 439: 路径 (9, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ439 : Fin 3 → Fin 1
s₄₅ₗ439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 440: 路径 (9, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ440 : Fin 3 → Fin 1
s₄₅ₗ440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 441: 路径 (9, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ441 : Fin 3 → Fin 1
s₄₅ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 442: 路径 (9, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ442 : Fin 3 → Fin 1
s₄₅ₗ442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 443: 路径 (9, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ443 : Fin 1 → Fin 1
s₄₅ₗ443 = (λ { fzero → fzero })

--   叶 444: 路径 (9, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ444 : Fin 1 → Fin 1
s₄₅ₗ444 = (λ { fzero → fzero })

--   叶 445: 路径 (9, 6, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ445 : Fin 1 → Fin 3 → Trit
A₄₅ₗ445 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ445 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ445 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ445 fzero fzero = refl
orth₄₅ₗ445 fzero (fsuc fzero) = refl
orth₄₅ₗ445 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ445 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ445 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ445 = line-bound≡ B₄₅ A₄₅ₗ445 9 refl

--   叶 446: 路径 (9, 6, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ446 : Fin 1 → Fin 3 → Trit
A₄₅ₗ446 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ446 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ446 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ446 fzero fzero = refl
orth₄₅ₗ446 fzero (fsuc fzero) = refl
orth₄₅ₗ446 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ446 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ446 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ446 = line-bound≡ B₄₅ A₄₅ₗ446 9 refl

--   叶 447: 路径 (9, 6, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ447 : Fin 3 → Fin 1
s₄₅ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 448: 路径 (9, 6, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ448 : Fin 3 → Fin 1
s₄₅ₗ448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 449: 路径 (9, 6, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ449 : Fin 3 → Fin 1
s₄₅ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (9, 6, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ450 : Fin 3 → Fin 1
s₄₅ₗ450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 451: 路径 (9, 6, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ451 : Fin 1 → Fin 1
s₄₅ₗ451 = (λ { fzero → fzero })

--   叶 452: 路径 (9, 6, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ452 : Fin 1 → Fin 1
s₄₅ₗ452 = (λ { fzero → fzero })

--   叶 453: 路径 (9, 6, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ453 : Fin 3 → Fin 1
s₄₅ₗ453 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 454: 路径 (9, 6, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ454 : Fin 3 → Fin 1
s₄₅ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 455: 路径 (9, 6, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ455 : Fin 3 → Fin 1
s₄₅ₗ455 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 456: 路径 (9, 6, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ456 : Fin 3 → Fin 1
s₄₅ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 457: 路径 (9, 6, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ457 : Fin 1 → Fin 1
s₄₅ₗ457 = (λ { fzero → fzero })

--   叶 458: 路径 (9, 6, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ458 : Fin 1 → Fin 1
s₄₅ₗ458 = (λ { fzero → fzero })

--   叶 459: 路径 (9, 6, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ459 : Fin 1 → Fin 3 → Trit
A₄₅ₗ459 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ459 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ459 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ459 fzero fzero = refl
orth₄₅ₗ459 fzero (fsuc fzero) = refl
orth₄₅ₗ459 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ459 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ459 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ459 = line-bound≡ B₄₅ A₄₅ₗ459 9 refl

--   叶 460: 路径 (9, 6, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ460 : Fin 3 → Fin 1
s₄₅ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 461: 路径 (9, 6, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ461 : Fin 3 → Fin 1
s₄₅ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 462: 路径 (9, 6, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ462 : Fin 3 → Fin 1
s₄₅ₗ462 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 463: 路径 (9, 6, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ463 : Fin 3 → Fin 1
s₄₅ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 464: 路径 (9, 6, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ464 : Fin 1 → Fin 1
s₄₅ₗ464 = (λ { fzero → fzero })

--   叶 465: 路径 (9, 6, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ465 : Fin 1 → Fin 1
s₄₅ₗ465 = (λ { fzero → fzero })

--   叶 466: 路径 (9, 6, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ466 : Fin 3 → Fin 1
s₄₅ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 467: 路径 (9, 6, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ467 : Fin 3 → Fin 1
s₄₅ₗ467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 468: 路径 (9, 6, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ468 : Fin 3 → Fin 1
s₄₅ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 469: 路径 (9, 6, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ469 : Fin 3 → Fin 1
s₄₅ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 470: 路径 (9, 6, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ470 : Fin 1 → Fin 1
s₄₅ₗ470 = (λ { fzero → fzero })

--   叶 471: 路径 (9, 6, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ471 : Fin 1 → Fin 1
s₄₅ₗ471 = (λ { fzero → fzero })

--   叶 472: 路径 (9, 6, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ472 : Fin 1 → Fin 3 → Trit
A₄₅ₗ472 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ472 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ472 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ472 fzero fzero = refl
orth₄₅ₗ472 fzero (fsuc fzero) = refl
orth₄₅ₗ472 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ472 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ472 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ472 = line-bound≡ B₄₅ A₄₅ₗ472 9 refl

--   叶 473: 路径 (9, 6, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ473 : Fin 1 → Fin 3 → Trit
A₄₅ₗ473 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ473 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ473 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ473 fzero fzero = refl
orth₄₅ₗ473 fzero (fsuc fzero) = refl
orth₄₅ₗ473 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ473 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ473 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ473 = line-bound≡ B₄₅ A₄₅ₗ473 9 refl

--   叶 474: 路径 (9, 6, 6, 6), 选格 [1, 2, 3], 平面, 块 6; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ474 : Fin 3 → Fin 1
s₄₅ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (9, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ475 : Fin 3 → Fin 1
s₄₅ₗ475 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 476: 路径 (9, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ476 : Fin 3 → Fin 1
s₄₅ₗ476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 477: 路径 (9, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ477 : Fin 3 → Fin 1
s₄₅ₗ477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 478: 路径 (9, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ478 : Fin 3 → Fin 1
s₄₅ₗ478 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 479: 路径 (9, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ479 : Fin 1 → Fin 1
s₄₅ₗ479 = (λ { fzero → fzero })

--   叶 480: 路径 (9, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ480 : Fin 1 → Fin 1
s₄₅ₗ480 = (λ { fzero → fzero })

--   叶 481: 路径 (9, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ481 : Fin 3 → Fin 1
s₄₅ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 482: 路径 (9, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ482 : Fin 3 → Fin 1
s₄₅ₗ482 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 483: 路径 (9, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ483 : Fin 3 → Fin 1
s₄₅ₗ483 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 484: 路径 (9, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ484 : Fin 3 → Fin 1
s₄₅ₗ484 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 485: 路径 (9, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ485 : Fin 1 → Fin 1
s₄₅ₗ485 = (λ { fzero → fzero })

--   叶 486: 路径 (9, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ486 : Fin 1 → Fin 1
s₄₅ₗ486 = (λ { fzero → fzero })

--   叶 487: 路径 (9, 7, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ487 : Fin 1 → Fin 3 → Trit
A₄₅ₗ487 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ487 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ487 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ487 fzero fzero = refl
orth₄₅ₗ487 fzero (fsuc fzero) = refl
orth₄₅ₗ487 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ487 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ487 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ487 = line-bound≡ B₄₅ A₄₅ₗ487 9 refl

--   叶 488: 路径 (9, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ488 : Fin 3 → Fin 1
s₄₅ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 489: 路径 (9, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ489 : Fin 3 → Fin 1
s₄₅ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 490: 路径 (9, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ490 : Fin 3 → Fin 1
s₄₅ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 491: 路径 (9, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ491 : Fin 3 → Fin 1
s₄₅ₗ491 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 492: 路径 (9, 7, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ492 : Fin 1 → Fin 1
s₄₅ₗ492 = (λ { fzero → fzero })

--   叶 493: 路径 (9, 7, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ493 : Fin 1 → Fin 1
s₄₅ₗ493 = (λ { fzero → fzero })

--   叶 494: 路径 (9, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ494 : Fin 3 → Fin 1
s₄₅ₗ494 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 495: 路径 (9, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ495 : Fin 3 → Fin 1
s₄₅ₗ495 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 496: 路径 (9, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ496 : Fin 3 → Fin 1
s₄₅ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 497: 路径 (9, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ497 : Fin 3 → Fin 1
s₄₅ₗ497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 498: 路径 (9, 7, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ498 : Fin 1 → Fin 1
s₄₅ₗ498 = (λ { fzero → fzero })

--   叶 499: 路径 (9, 7, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ499 : Fin 1 → Fin 1
s₄₅ₗ499 = (λ { fzero → fzero })

--   叶 500: 路径 (9, 7, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ500 : Fin 1 → Fin 3 → Trit
A₄₅ₗ500 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ500 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ500 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ500 fzero fzero = refl
orth₄₅ₗ500 fzero (fsuc fzero) = refl
orth₄₅ₗ500 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ500 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ500 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ500 = line-bound≡ B₄₅ A₄₅ₗ500 9 refl

--   叶 501: 路径 (9, 7, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ501 : Fin 1 → Fin 3 → Trit
A₄₅ₗ501 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ501 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ501 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ501 fzero fzero = refl
orth₄₅ₗ501 fzero (fsuc fzero) = refl
orth₄₅ₗ501 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ501 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ501 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ501 = line-bound≡ B₄₅ A₄₅ₗ501 9 refl

--   叶 502: 路径 (9, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ502 : Fin 3 → Fin 1
s₄₅ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 503: 路径 (9, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ503 : Fin 3 → Fin 1
s₄₅ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 504: 路径 (9, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ504 : Fin 3 → Fin 1
s₄₅ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 505: 路径 (9, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ505 : Fin 3 → Fin 1
s₄₅ₗ505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 506: 路径 (9, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ506 : Fin 1 → Fin 1
s₄₅ₗ506 = (λ { fzero → fzero })

--   叶 507: 路径 (9, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ507 : Fin 1 → Fin 1
s₄₅ₗ507 = (λ { fzero → fzero })

--   叶 508: 路径 (9, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ508 : Fin 3 → Fin 1
s₄₅ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 509: 路径 (9, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ509 : Fin 3 → Fin 1
s₄₅ₗ509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 510: 路径 (9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ510 : Fin 3 → Fin 1
s₄₅ₗ510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 511: 路径 (9, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ511 : Fin 3 → Fin 1
s₄₅ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 512: 路径 (9, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ512 : Fin 1 → Fin 1
s₄₅ₗ512 = (λ { fzero → fzero })

--   叶 513: 路径 (9, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ513 : Fin 1 → Fin 1
s₄₅ₗ513 = (λ { fzero → fzero })

--   叶 514: 路径 (9, 7, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ514 : Fin 1 → Fin 3 → Trit
A₄₅ₗ514 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ514 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ514 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ514 fzero fzero = refl
orth₄₅ₗ514 fzero (fsuc fzero) = refl
orth₄₅ₗ514 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ514 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ514 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ514 = line-bound≡ B₄₅ A₄₅ₗ514 9 refl

--   叶 515: 路径 (9, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ515 : Fin 3 → Fin 1
s₄₅ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 516: 路径 (9, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ516 : Fin 3 → Fin 1
s₄₅ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 517: 路径 (9, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ517 : Fin 3 → Fin 1
s₄₅ₗ517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 518: 路径 (9, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ518 : Fin 3 → Fin 1
s₄₅ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 519: 路径 (9, 7, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ519 : Fin 1 → Fin 1
s₄₅ₗ519 = (λ { fzero → fzero })

--   叶 520: 路径 (9, 7, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ520 : Fin 1 → Fin 1
s₄₅ₗ520 = (λ { fzero → fzero })

--   叶 521: 路径 (9, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ521 : Fin 3 → Fin 1
s₄₅ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 522: 路径 (9, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ522 : Fin 3 → Fin 1
s₄₅ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 523: 路径 (9, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ523 : Fin 3 → Fin 1
s₄₅ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 524: 路径 (9, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ524 : Fin 3 → Fin 1
s₄₅ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 525: 路径 (9, 7, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ525 : Fin 1 → Fin 1
s₄₅ₗ525 = (λ { fzero → fzero })

--   叶 526: 路径 (9, 7, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ526 : Fin 1 → Fin 1
s₄₅ₗ526 = (λ { fzero → fzero })

--   叶 527: 路径 (9, 7, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ527 : Fin 1 → Fin 3 → Trit
A₄₅ₗ527 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ527 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ527 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ527 fzero fzero = refl
orth₄₅ₗ527 fzero (fsuc fzero) = refl
orth₄₅ₗ527 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ527 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ527 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ527 = line-bound≡ B₄₅ A₄₅ₗ527 9 refl

--   叶 528: 路径 (9, 7, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ528 : Fin 1 → Fin 3 → Trit
A₄₅ₗ528 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ528 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ528 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ528 fzero fzero = refl
orth₄₅ₗ528 fzero (fsuc fzero) = refl
orth₄₅ₗ528 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ528 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ528 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ528 = line-bound≡ B₄₅ A₄₅ₗ528 9 refl

--   叶 529: 路径 (9, 7, 6, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ529 : Fin 1 → Fin 3 → Trit
A₄₅ₗ529 fzero = vec₃ T₁ T₁ T₁
orth₄₅ₗ529 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ529 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ529 fzero fzero = refl
orth₄₅ₗ529 fzero (fsuc fzero) = refl
orth₄₅ₗ529 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ529 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ529 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ529 = line-bound≡ B₄₅ A₄₅ₗ529 9 refl

--   叶 530: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ530 : Fin 2 → Fin 1
s₄₅ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 531: 路径 (9, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ531 : Fin 3 → Fin 1
s₄₅ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 532: 路径 (9, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ532 : Fin 3 → Fin 1
s₄₅ₗ532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 533: 路径 (9, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ533 : Fin 3 → Fin 1
s₄₅ₗ533 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 534: 路径 (9, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ534 : Fin 3 → Fin 1
s₄₅ₗ534 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 535: 路径 (9, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ535 : Fin 1 → Fin 1
s₄₅ₗ535 = (λ { fzero → fzero })

--   叶 536: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ536 : Fin 1 → Fin 1
s₄₅ₗ536 = (λ { fzero → fzero })

--   叶 537: 路径 (9, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ537 : Fin 3 → Fin 1
s₄₅ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 538: 路径 (9, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ538 : Fin 3 → Fin 1
s₄₅ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 539: 路径 (9, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ539 : Fin 3 → Fin 1
s₄₅ₗ539 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 540: 路径 (9, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ540 : Fin 3 → Fin 1
s₄₅ₗ540 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 541: 路径 (9, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ541 : Fin 1 → Fin 1
s₄₅ₗ541 = (λ { fzero → fzero })

--   叶 542: 路径 (9, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ542 : Fin 1 → Fin 1
s₄₅ₗ542 = (λ { fzero → fzero })

--   叶 543: 路径 (9, 8, 4, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ543 : Fin 1 → Fin 3 → Trit
A₄₅ₗ543 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ543 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ543 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ543 fzero fzero = refl
orth₄₅ₗ543 fzero (fsuc fzero) = refl
orth₄₅ₗ543 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ543 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ543 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ543 = line-bound≡ B₄₅ A₄₅ₗ543 9 refl

--   叶 544: 路径 (9, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ544 : Fin 3 → Fin 1
s₄₅ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 545: 路径 (9, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ545 : Fin 3 → Fin 1
s₄₅ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 546: 路径 (9, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ546 : Fin 3 → Fin 1
s₄₅ₗ546 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 547: 路径 (9, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ547 : Fin 3 → Fin 1
s₄₅ₗ547 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 548: 路径 (9, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ548 : Fin 1 → Fin 1
s₄₅ₗ548 = (λ { fzero → fzero })

--   叶 549: 路径 (9, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ549 : Fin 1 → Fin 1
s₄₅ₗ549 = (λ { fzero → fzero })

--   叶 550: 路径 (9, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ550 : Fin 3 → Fin 1
s₄₅ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 551: 路径 (9, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ551 : Fin 3 → Fin 1
s₄₅ₗ551 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 552: 路径 (9, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ552 : Fin 3 → Fin 1
s₄₅ₗ552 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 553: 路径 (9, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ553 : Fin 3 → Fin 1
s₄₅ₗ553 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 554: 路径 (9, 8, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ554 : Fin 1 → Fin 1
s₄₅ₗ554 = (λ { fzero → fzero })

--   叶 555: 路径 (9, 8, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ555 : Fin 1 → Fin 1
s₄₅ₗ555 = (λ { fzero → fzero })

--   叶 556: 路径 (9, 8, 5, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ556 : Fin 1 → Fin 3 → Trit
A₄₅ₗ556 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ556 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ556 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ556 fzero fzero = refl
orth₄₅ₗ556 fzero (fsuc fzero) = refl
orth₄₅ₗ556 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ556 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ556 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ556 = line-bound≡ B₄₅ A₄₅ₗ556 9 refl

--   叶 557: 路径 (9, 8, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ557 : Fin 1 → Fin 3 → Trit
A₄₅ₗ557 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ557 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ557 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ557 fzero fzero = refl
orth₄₅ₗ557 fzero (fsuc fzero) = refl
orth₄₅ₗ557 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ557 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ557 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ557 = line-bound≡ B₄₅ A₄₅ₗ557 9 refl

--   叶 558: 路径 (9, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ558 : Fin 3 → Fin 1
s₄₅ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 559: 路径 (9, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ559 : Fin 3 → Fin 1
s₄₅ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 560: 路径 (9, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ560 : Fin 3 → Fin 1
s₄₅ₗ560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 561: 路径 (9, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ561 : Fin 3 → Fin 1
s₄₅ₗ561 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 562: 路径 (9, 8, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ562 : Fin 1 → Fin 1
s₄₅ₗ562 = (λ { fzero → fzero })

--   叶 563: 路径 (9, 8, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ563 : Fin 1 → Fin 1
s₄₅ₗ563 = (λ { fzero → fzero })

--   叶 564: 路径 (9, 8, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ564 : Fin 3 → Fin 1
s₄₅ₗ564 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 565: 路径 (9, 8, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ565 : Fin 3 → Fin 1
s₄₅ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 566: 路径 (9, 8, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ566 : Fin 3 → Fin 1
s₄₅ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 567: 路径 (9, 8, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ567 : Fin 3 → Fin 1
s₄₅ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 568: 路径 (9, 8, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ568 : Fin 1 → Fin 1
s₄₅ₗ568 = (λ { fzero → fzero })

--   叶 569: 路径 (9, 8, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ569 : Fin 1 → Fin 1
s₄₅ₗ569 = (λ { fzero → fzero })

--   叶 570: 路径 (9, 8, 6, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ570 : Fin 1 → Fin 3 → Trit
A₄₅ₗ570 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ570 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ570 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ570 fzero fzero = refl
orth₄₅ₗ570 fzero (fsuc fzero) = refl
orth₄₅ₗ570 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ570 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ570 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ570 = line-bound≡ B₄₅ A₄₅ₗ570 9 refl

--   叶 571: 路径 (9, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ571 : Fin 3 → Fin 1
s₄₅ₗ571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 572: 路径 (9, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ572 : Fin 3 → Fin 1
s₄₅ₗ572 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 573: 路径 (9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ573 : Fin 3 → Fin 1
s₄₅ₗ573 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 574: 路径 (9, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ574 : Fin 3 → Fin 1
s₄₅ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 575: 路径 (9, 8, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ575 : Fin 1 → Fin 1
s₄₅ₗ575 = (λ { fzero → fzero })

--   叶 576: 路径 (9, 8, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ576 : Fin 1 → Fin 1
s₄₅ₗ576 = (λ { fzero → fzero })

--   叶 577: 路径 (9, 8, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ577 : Fin 3 → Fin 1
s₄₅ₗ577 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 578: 路径 (9, 8, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ578 : Fin 3 → Fin 1
s₄₅ₗ578 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 579: 路径 (9, 8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ579 : Fin 3 → Fin 1
s₄₅ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 580: 路径 (9, 8, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ580 : Fin 3 → Fin 1
s₄₅ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 581: 路径 (9, 8, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ581 : Fin 1 → Fin 1
s₄₅ₗ581 = (λ { fzero → fzero })

--   叶 582: 路径 (9, 8, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ582 : Fin 1 → Fin 1
s₄₅ₗ582 = (λ { fzero → fzero })

--   叶 583: 路径 (9, 8, 6, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ583 : Fin 1 → Fin 3 → Trit
A₄₅ₗ583 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ583 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ583 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ583 fzero fzero = refl
orth₄₅ₗ583 fzero (fsuc fzero) = refl
orth₄₅ₗ583 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ583 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ583 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ583 = line-bound≡ B₄₅ A₄₅ₗ583 9 refl

--   叶 584: 路径 (9, 8, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ584 : Fin 1 → Fin 3 → Trit
A₄₅ₗ584 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ584 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ584 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ584 fzero fzero = refl
orth₄₅ₗ584 fzero (fsuc fzero) = refl
orth₄₅ₗ584 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ584 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ584 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ584 = line-bound≡ B₄₅ A₄₅ₗ584 9 refl

--   叶 585: 路径 (9, 8, 6, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ585 : Fin 1 → Fin 3 → Trit
A₄₅ₗ585 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ585 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ585 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ585 fzero fzero = refl
orth₄₅ₗ585 fzero (fsuc fzero) = refl
orth₄₅ₗ585 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ585 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ585 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ585 = line-bound≡ B₄₅ A₄₅ₗ585 9 refl

--   叶 586: 路径 (9, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ586 : Fin 3 → Fin 1
s₄₅ₗ586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 587: 路径 (9, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ587 : Fin 3 → Fin 1
s₄₅ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 588: 路径 (9, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ588 : Fin 3 → Fin 1
s₄₅ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 589: 路径 (9, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ589 : Fin 3 → Fin 1
s₄₅ₗ589 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 590: 路径 (9, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ590 : Fin 1 → Fin 1
s₄₅ₗ590 = (λ { fzero → fzero })

--   叶 591: 路径 (9, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ591 : Fin 1 → Fin 1
s₄₅ₗ591 = (λ { fzero → fzero })

--   叶 592: 路径 (9, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ592 : Fin 3 → Fin 1
s₄₅ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 593: 路径 (9, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ593 : Fin 3 → Fin 1
s₄₅ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 594: 路径 (9, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ594 : Fin 3 → Fin 1
s₄₅ₗ594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 595: 路径 (9, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ595 : Fin 3 → Fin 1
s₄₅ₗ595 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 596: 路径 (9, 8, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ596 : Fin 1 → Fin 1
s₄₅ₗ596 = (λ { fzero → fzero })

--   叶 597: 路径 (9, 8, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ597 : Fin 1 → Fin 1
s₄₅ₗ597 = (λ { fzero → fzero })

--   叶 598: 路径 (9, 8, 7, 4, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ598 : Fin 1 → Fin 3 → Trit
A₄₅ₗ598 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ598 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ598 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ598 fzero fzero = refl
orth₄₅ₗ598 fzero (fsuc fzero) = refl
orth₄₅ₗ598 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ598 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ598 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ598 = line-bound≡ B₄₅ A₄₅ₗ598 9 refl

--   叶 599: 路径 (9, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ599 : Fin 3 → Fin 1
s₄₅ₗ599 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 600: 路径 (9, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ600 : Fin 3 → Fin 1
s₄₅ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 601: 路径 (9, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ601 : Fin 3 → Fin 1
s₄₅ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 602: 路径 (9, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ602 : Fin 3 → Fin 1
s₄₅ₗ602 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 603: 路径 (9, 8, 7, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ603 : Fin 1 → Fin 1
s₄₅ₗ603 = (λ { fzero → fzero })

--   叶 604: 路径 (9, 8, 7, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ604 : Fin 1 → Fin 1
s₄₅ₗ604 = (λ { fzero → fzero })

--   叶 605: 路径 (9, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ605 : Fin 3 → Fin 1
s₄₅ₗ605 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 606: 路径 (9, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ606 : Fin 3 → Fin 1
s₄₅ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (9, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ607 : Fin 3 → Fin 1
s₄₅ₗ607 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 608: 路径 (9, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ608 : Fin 3 → Fin 1
s₄₅ₗ608 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 609: 路径 (9, 8, 7, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ609 : Fin 1 → Fin 1
s₄₅ₗ609 = (λ { fzero → fzero })

--   叶 610: 路径 (9, 8, 7, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ610 : Fin 1 → Fin 1
s₄₅ₗ610 = (λ { fzero → fzero })

--   叶 611: 路径 (9, 8, 7, 5, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ611 : Fin 1 → Fin 3 → Trit
A₄₅ₗ611 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ611 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ611 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ611 fzero fzero = refl
orth₄₅ₗ611 fzero (fsuc fzero) = refl
orth₄₅ₗ611 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ611 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ611 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ611 = line-bound≡ B₄₅ A₄₅ₗ611 9 refl

--   叶 612: 路径 (9, 8, 7, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ612 : Fin 1 → Fin 3 → Trit
A₄₅ₗ612 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ612 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ612 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ612 fzero fzero = refl
orth₄₅ₗ612 fzero (fsuc fzero) = refl
orth₄₅ₗ612 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ612 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ612 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ612 = line-bound≡ B₄₅ A₄₅ₗ612 9 refl

--   叶 613: 路径 (9, 8, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ613 : Fin 3 → Fin 1
s₄₅ₗ613 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 614: 路径 (9, 8, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ614 : Fin 3 → Fin 1
s₄₅ₗ614 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 615: 路径 (9, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ615 : Fin 3 → Fin 1
s₄₅ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 616: 路径 (9, 8, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ616 : Fin 3 → Fin 1
s₄₅ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 617: 路径 (9, 8, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ617 : Fin 1 → Fin 1
s₄₅ₗ617 = (λ { fzero → fzero })

--   叶 618: 路径 (9, 8, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ618 : Fin 1 → Fin 1
s₄₅ₗ618 = (λ { fzero → fzero })

--   叶 619: 路径 (9, 8, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ619 : Fin 3 → Fin 1
s₄₅ₗ619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 620: 路径 (9, 8, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ620 : Fin 3 → Fin 1
s₄₅ₗ620 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 621: 路径 (9, 8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ621 : Fin 3 → Fin 1
s₄₅ₗ621 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 622: 路径 (9, 8, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ622 : Fin 3 → Fin 1
s₄₅ₗ622 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 623: 路径 (9, 8, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ623 : Fin 1 → Fin 1
s₄₅ₗ623 = (λ { fzero → fzero })

--   叶 624: 路径 (9, 8, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ624 : Fin 1 → Fin 1
s₄₅ₗ624 = (λ { fzero → fzero })

--   叶 625: 路径 (9, 8, 7, 6, 4, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ625 : Fin 1 → Fin 3 → Trit
A₄₅ₗ625 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ625 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ625 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ625 fzero fzero = refl
orth₄₅ₗ625 fzero (fsuc fzero) = refl
orth₄₅ₗ625 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ625 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ625 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ625 = line-bound≡ B₄₅ A₄₅ₗ625 9 refl

--   叶 626: 路径 (9, 8, 7, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ626 : Fin 3 → Fin 1
s₄₅ₗ626 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 627: 路径 (9, 8, 7, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ627 : Fin 3 → Fin 1
s₄₅ₗ627 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 628: 路径 (9, 8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ628 : Fin 3 → Fin 1
s₄₅ₗ628 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 629: 路径 (9, 8, 7, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ629 : Fin 3 → Fin 1
s₄₅ₗ629 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 630: 路径 (9, 8, 7, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ630 : Fin 1 → Fin 1
s₄₅ₗ630 = (λ { fzero → fzero })

--   叶 631: 路径 (9, 8, 7, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ631 : Fin 1 → Fin 1
s₄₅ₗ631 = (λ { fzero → fzero })

--   叶 632: 路径 (9, 8, 7, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ632 : Fin 3 → Fin 1
s₄₅ₗ632 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 633: 路径 (9, 8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ633 : Fin 3 → Fin 1
s₄₅ₗ633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 634: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ634 : Fin 3 → Fin 1
s₄₅ₗ634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 635: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ635 : Fin 3 → Fin 1
s₄₅ₗ635 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 636: 路径 (9, 8, 7, 6, 5, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ636 : Fin 1 → Fin 1
s₄₅ₗ636 = (λ { fzero → fzero })

--   叶 637: 路径 (9, 8, 7, 6, 5, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ637 : Fin 1 → Fin 1
s₄₅ₗ637 = (λ { fzero → fzero })

--   叶 638: 路径 (9, 8, 7, 6, 5, 4, 4), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ638 : Fin 1 → Fin 3 → Trit
A₄₅ₗ638 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ638 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ638 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ638 fzero fzero = refl
orth₄₅ₗ638 fzero (fsuc fzero) = refl
orth₄₅ₗ638 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ638 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ638 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ638 = line-bound≡ B₄₅ A₄₅ₗ638 9 refl

--   叶 639: 路径 (9, 8, 7, 6, 5, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ639 : Fin 1 → Fin 3 → Trit
A₄₅ₗ639 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ639 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ639 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ639 fzero fzero = refl
orth₄₅ₗ639 fzero (fsuc fzero) = refl
orth₄₅ₗ639 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ639 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ639 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ639 = line-bound≡ B₄₅ A₄₅ₗ639 9 refl

--   叶 640: 路径 (9, 8, 7, 6, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ640 : Fin 1 → Fin 3 → Trit
A₄₅ₗ640 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ640 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ640 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ640 fzero fzero = refl
orth₄₅ₗ640 fzero (fsuc fzero) = refl
orth₄₅ₗ640 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ640 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ640 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ640 = line-bound≡ B₄₅ A₄₅ₗ640 9 refl

--   叶 641: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ641 : Fin 2 → Fin 1
s₄₅ₗ641 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 642: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ642 : Fin 2 → Fin 1
s₄₅ₗ642 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 643: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ643 : Fin 2 → Fin 1
s₄₅ₗ643 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₄₅k₀t₉ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
sub₄₅k₀t₉ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ643 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ642 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ641 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ640 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ640 9 hyp₄₅ₗ640 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ639 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ639 9 hyp₄₅ₗ639 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 3 A₄₅ₗ638 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ638 9 hyp₄₅ₗ638 ≤-refl
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ637 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ636 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ635 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ632 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ631 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ630 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ629 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ628 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ627 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ626 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ625 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ625 9 hyp₄₅ₗ625 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ624 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ623 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ622 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ621 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ620 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ618 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ617 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ614 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ613 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ612 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ612 9 hyp₄₅ₗ612 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ611 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ611 9 hyp₄₅ₗ611 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ610 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ609 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ608 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ607 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ605 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ604 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ603 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ602 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ599 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ598 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ598 9 hyp₄₅ₗ598 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ597 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ596 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ595 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ591 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ590 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ589 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ585 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ585 9 hyp₄₅ₗ585 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ584 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ584 9 hyp₄₅ₗ584 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ583 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ583 9 hyp₄₅ₗ583 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ582 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ581 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ578 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ577 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ576 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ575 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ573 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ572 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ570 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ570 9 hyp₄₅ₗ570 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ569 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ568 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ564 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ563 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ562 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ561 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ557 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ557 9 hyp₄₅ₗ557 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ556 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ556 9 hyp₄₅ₗ556 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ555 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ554 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ553 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ552 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ551 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ549 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ548 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ547 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ546 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ543 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ543 9 hyp₄₅ₗ543 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ542 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ541 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ540 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ539 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ536 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ535 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ534 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ533 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ529 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ529 9 hyp₄₅ₗ529 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ528 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ528 9 hyp₄₅ₗ528 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ527 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ527 9 hyp₄₅ₗ527 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ526 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ525 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ520 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ519 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ514 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ514 9 hyp₄₅ₗ514 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ513 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ512 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ507 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ506 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ501 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ501 9 hyp₄₅ₗ501 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ500 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ500 9 hyp₄₅ₗ500 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ499 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ498 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ495 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ494 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ493 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ492 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ491 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ487 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ487 9 hyp₄₅ₗ487 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ486 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ485 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ484 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ483 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ482 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ480 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ479 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ478 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ475 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ6 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ473 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ473 9 hyp₄₅ₗ473 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ472 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ472 9 hyp₄₅ₗ472 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ471 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ470 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ465 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ464 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ462 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ459 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ459 9 hyp₄₅ₗ459 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ458 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ457 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ455 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ453 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ452 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ451 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ446 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ446 9 hyp₄₅ₗ446 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ445 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ445 9 hyp₄₅ₗ445 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ444 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ443 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ438 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ437 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ434 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ433 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ432 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ432 9 hyp₄₅ₗ432 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ431 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ430 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ428 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ426 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ425 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ424 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ423 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ421 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ419 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ419 9 hyp₄₅ₗ419 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ418 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ418 9 hyp₄₅ₗ418 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ417 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ416 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ413 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ412 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ411 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ410 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ407 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ406 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ405 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ405 9 hyp₄₅ₗ405 ≤-refl
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ404 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ403 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ401 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ400 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ399 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ398 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ397 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ394 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ393 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 10: 路径 (10), 306 片叶子
--   叶 644: 路径 (10, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ644 : Fin 3 → Fin 1
s₄₅ₗ644 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 645: 路径 (10, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ645 : Fin 3 → Fin 1
s₄₅ₗ645 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 646: 路径 (10, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ646 : Fin 3 → Fin 1
s₄₅ₗ646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 647: 路径 (10, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ647 : Fin 3 → Fin 1
s₄₅ₗ647 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 648: 路径 (10, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ648 : Fin 1 → Fin 1
s₄₅ₗ648 = (λ { fzero → fzero })

--   叶 649: 路径 (10, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ649 : Fin 1 → Fin 1
s₄₅ₗ649 = (λ { fzero → fzero })

--   叶 650: 路径 (10, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ650 : Fin 3 → Fin 1
s₄₅ₗ650 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 651: 路径 (10, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ651 : Fin 3 → Fin 1
s₄₅ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 652: 路径 (10, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ652 : Fin 3 → Fin 1
s₄₅ₗ652 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 653: 路径 (10, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ653 : Fin 3 → Fin 1
s₄₅ₗ653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 654: 路径 (10, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ654 : Fin 1 → Fin 1
s₄₅ₗ654 = (λ { fzero → fzero })

--   叶 655: 路径 (10, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ655 : Fin 1 → Fin 1
s₄₅ₗ655 = (λ { fzero → fzero })

--   叶 656: 路径 (10, 4, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ656 : Fin 3 → Fin 1
s₄₅ₗ656 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 657: 路径 (10, 4, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ657 : Fin 3 → Fin 1
s₄₅ₗ657 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 658: 路径 (10, 4, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ658 : Fin 3 → Fin 1
s₄₅ₗ658 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 659: 路径 (10, 4, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ659 : Fin 3 → Fin 1
s₄₅ₗ659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 660: 路径 (10, 4, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ660 : Fin 1 → Fin 1
s₄₅ₗ660 = (λ { fzero → fzero })

--   叶 661: 路径 (10, 4, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ661 : Fin 1 → Fin 1
s₄₅ₗ661 = (λ { fzero → fzero })

--   叶 662: 路径 (10, 4, 4, 4), 选格 [1, 2, 3], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ662 : Fin 3 → Fin 1
s₄₅ₗ662 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 663: 路径 (10, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ663 : Fin 3 → Fin 1
s₄₅ₗ663 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 664: 路径 (10, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ664 : Fin 3 → Fin 1
s₄₅ₗ664 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 665: 路径 (10, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ665 : Fin 3 → Fin 1
s₄₅ₗ665 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 666: 路径 (10, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ666 : Fin 3 → Fin 1
s₄₅ₗ666 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 667: 路径 (10, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ667 : Fin 1 → Fin 1
s₄₅ₗ667 = (λ { fzero → fzero })

--   叶 668: 路径 (10, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ668 : Fin 1 → Fin 1
s₄₅ₗ668 = (λ { fzero → fzero })

--   叶 669: 路径 (10, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ669 : Fin 3 → Fin 1
s₄₅ₗ669 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 670: 路径 (10, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ670 : Fin 3 → Fin 1
s₄₅ₗ670 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 671: 路径 (10, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ671 : Fin 3 → Fin 1
s₄₅ₗ671 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 672: 路径 (10, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ672 : Fin 3 → Fin 1
s₄₅ₗ672 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 673: 路径 (10, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ673 : Fin 1 → Fin 1
s₄₅ₗ673 = (λ { fzero → fzero })

--   叶 674: 路径 (10, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ674 : Fin 1 → Fin 1
s₄₅ₗ674 = (λ { fzero → fzero })

--   叶 675: 路径 (10, 5, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ675 : Fin 3 → Fin 1
s₄₅ₗ675 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 676: 路径 (10, 5, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ676 : Fin 3 → Fin 1
s₄₅ₗ676 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 677: 路径 (10, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ677 : Fin 3 → Fin 1
s₄₅ₗ677 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 678: 路径 (10, 5, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ678 : Fin 3 → Fin 1
s₄₅ₗ678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 679: 路径 (10, 5, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ679 : Fin 1 → Fin 1
s₄₅ₗ679 = (λ { fzero → fzero })

--   叶 680: 路径 (10, 5, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ680 : Fin 1 → Fin 1
s₄₅ₗ680 = (λ { fzero → fzero })

--   叶 681: 路径 (10, 5, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ681 : Fin 3 → Fin 1
s₄₅ₗ681 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 682: 路径 (10, 5, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ682 : Fin 1 → Fin 3 → Trit
A₄₅ₗ682 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ682 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ682 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ682 fzero fzero = refl
orth₄₅ₗ682 fzero (fsuc fzero) = refl
orth₄₅ₗ682 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ682 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ682 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ682 = line-bound≡ B₄₅ A₄₅ₗ682 9 refl

--   叶 683: 路径 (10, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ683 : Fin 3 → Fin 1
s₄₅ₗ683 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 684: 路径 (10, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ684 : Fin 3 → Fin 1
s₄₅ₗ684 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 685: 路径 (10, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ685 : Fin 3 → Fin 1
s₄₅ₗ685 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 686: 路径 (10, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ686 : Fin 3 → Fin 1
s₄₅ₗ686 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 687: 路径 (10, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ687 : Fin 1 → Fin 1
s₄₅ₗ687 = (λ { fzero → fzero })

--   叶 688: 路径 (10, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ688 : Fin 1 → Fin 1
s₄₅ₗ688 = (λ { fzero → fzero })

--   叶 689: 路径 (10, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ689 : Fin 3 → Fin 1
s₄₅ₗ689 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 690: 路径 (10, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ690 : Fin 3 → Fin 1
s₄₅ₗ690 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 691: 路径 (10, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ691 : Fin 3 → Fin 1
s₄₅ₗ691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 692: 路径 (10, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ692 : Fin 3 → Fin 1
s₄₅ₗ692 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 693: 路径 (10, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ693 : Fin 1 → Fin 1
s₄₅ₗ693 = (λ { fzero → fzero })

--   叶 694: 路径 (10, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ694 : Fin 1 → Fin 1
s₄₅ₗ694 = (λ { fzero → fzero })

--   叶 695: 路径 (10, 6, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ695 : Fin 3 → Fin 1
s₄₅ₗ695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 696: 路径 (10, 6, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ696 : Fin 3 → Fin 1
s₄₅ₗ696 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 697: 路径 (10, 6, 4, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ697 : Fin 3 → Fin 1
s₄₅ₗ697 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 698: 路径 (10, 6, 4, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ698 : Fin 3 → Fin 1
s₄₅ₗ698 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 699: 路径 (10, 6, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ699 : Fin 1 → Fin 1
s₄₅ₗ699 = (λ { fzero → fzero })

--   叶 700: 路径 (10, 6, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ700 : Fin 1 → Fin 1
s₄₅ₗ700 = (λ { fzero → fzero })

--   叶 701: 路径 (10, 6, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ701 : Fin 3 → Fin 1
s₄₅ₗ701 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 702: 路径 (10, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ702 : Fin 3 → Fin 1
s₄₅ₗ702 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 703: 路径 (10, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ703 : Fin 3 → Fin 1
s₄₅ₗ703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 704: 路径 (10, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ704 : Fin 3 → Fin 1
s₄₅ₗ704 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 705: 路径 (10, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ705 : Fin 3 → Fin 1
s₄₅ₗ705 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 706: 路径 (10, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ706 : Fin 1 → Fin 1
s₄₅ₗ706 = (λ { fzero → fzero })

--   叶 707: 路径 (10, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ707 : Fin 1 → Fin 1
s₄₅ₗ707 = (λ { fzero → fzero })

--   叶 708: 路径 (10, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ708 : Fin 3 → Fin 1
s₄₅ₗ708 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 709: 路径 (10, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ709 : Fin 3 → Fin 1
s₄₅ₗ709 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 710: 路径 (10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ710 : Fin 3 → Fin 1
s₄₅ₗ710 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 711: 路径 (10, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ711 : Fin 3 → Fin 1
s₄₅ₗ711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 712: 路径 (10, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ712 : Fin 1 → Fin 1
s₄₅ₗ712 = (λ { fzero → fzero })

--   叶 713: 路径 (10, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ713 : Fin 1 → Fin 1
s₄₅ₗ713 = (λ { fzero → fzero })

--   叶 714: 路径 (10, 6, 5, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ714 : Fin 3 → Fin 1
s₄₅ₗ714 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 715: 路径 (10, 6, 5, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ715 : Fin 3 → Fin 1
s₄₅ₗ715 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 716: 路径 (10, 6, 5, 4, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ716 : Fin 3 → Fin 1
s₄₅ₗ716 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 717: 路径 (10, 6, 5, 4, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ717 : Fin 3 → Fin 1
s₄₅ₗ717 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 718: 路径 (10, 6, 5, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ718 : Fin 1 → Fin 1
s₄₅ₗ718 = (λ { fzero → fzero })

--   叶 719: 路径 (10, 6, 5, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ719 : Fin 1 → Fin 1
s₄₅ₗ719 = (λ { fzero → fzero })

--   叶 720: 路径 (10, 6, 5, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ720 : Fin 3 → Fin 1
s₄₅ₗ720 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 721: 路径 (10, 6, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ721 : Fin 1 → Fin 3 → Trit
A₄₅ₗ721 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ721 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ721 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ721 fzero fzero = refl
orth₄₅ₗ721 fzero (fsuc fzero) = refl
orth₄₅ₗ721 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ721 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ721 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ721 = line-bound≡ B₄₅ A₄₅ₗ721 9 refl

--   叶 722: 路径 (10, 6, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ722 : Fin 1 → Fin 3 → Trit
A₄₅ₗ722 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ722 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ722 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ722 fzero fzero = refl
orth₄₅ₗ722 fzero (fsuc fzero) = refl
orth₄₅ₗ722 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ722 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ722 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ722 = line-bound≡ B₄₅ A₄₅ₗ722 9 refl

--   叶 723: 路径 (10, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ723 : Fin 3 → Fin 1
s₄₅ₗ723 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 724: 路径 (10, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ724 : Fin 3 → Fin 1
s₄₅ₗ724 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 725: 路径 (10, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ725 : Fin 3 → Fin 1
s₄₅ₗ725 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 726: 路径 (10, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ726 : Fin 3 → Fin 1
s₄₅ₗ726 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 727: 路径 (10, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ727 : Fin 1 → Fin 1
s₄₅ₗ727 = (λ { fzero → fzero })

--   叶 728: 路径 (10, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ728 : Fin 1 → Fin 1
s₄₅ₗ728 = (λ { fzero → fzero })

--   叶 729: 路径 (10, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ729 : Fin 3 → Fin 1
s₄₅ₗ729 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 730: 路径 (10, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ730 : Fin 3 → Fin 1
s₄₅ₗ730 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 731: 路径 (10, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ731 : Fin 3 → Fin 1
s₄₅ₗ731 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 732: 路径 (10, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ732 : Fin 3 → Fin 1
s₄₅ₗ732 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 733: 路径 (10, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ733 : Fin 1 → Fin 1
s₄₅ₗ733 = (λ { fzero → fzero })

--   叶 734: 路径 (10, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ734 : Fin 1 → Fin 1
s₄₅ₗ734 = (λ { fzero → fzero })

--   叶 735: 路径 (10, 7, 4, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ735 : Fin 3 → Fin 1
s₄₅ₗ735 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 736: 路径 (10, 7, 4, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ736 : Fin 3 → Fin 1
s₄₅ₗ736 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 737: 路径 (10, 7, 4, 4, 1, 1), 选格 [0, 1, 2, 3, 4, 5], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ737 : Fin 1 → Fin 3 → Trit
A₄₅ₗ737 fzero = vec₃ T₀ T₁ T₀
M₄₅ₗ737 : Fin 6 → Fin 6
M₄₅ₗ737 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ737 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
M₄₅ₗ737 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ737 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₄₅ₗ737 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ737 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ737 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ737 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ737 q)) k)) ≡ T₀
orth₄₅ₗ737 fzero fzero = refl
orth₄₅ₗ737 fzero (fsuc fzero) = refl
orth₄₅ₗ737 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ737 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ737 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ737 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ737-inj : ∀ q q′ → M₄₅ₗ737 q ≡ M₄₅ₗ737 q′ → q ≡ q′
M₄₅ₗ737-inj fzero fzero refl = refl
M₄₅ₗ737-inj fzero (fsuc fzero) ()
M₄₅ₗ737-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ737-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ737-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ737-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ737-inj (fsuc fzero) fzero ()
M₄₅ₗ737-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ737-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ737-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ737-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ737-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ737-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ737-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ737-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ737-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ737-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ737-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ737-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ737-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ737 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ737 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ737 = line-bound≡ B₄₅ A₄₅ₗ737 6 refl

--   叶 738: 路径 (10, 7, 4, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ738 : Fin 1 → Fin 1
s₄₅ₗ738 = (λ { fzero → fzero })

--   叶 739: 路径 (10, 7, 4, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ739 : Fin 1 → Fin 1
s₄₅ₗ739 = (λ { fzero → fzero })

--   叶 740: 路径 (10, 7, 4, 4, 4), 选格 [2, 3, 4], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ740 : Fin 3 → Fin 1
s₄₅ₗ740 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 741: 路径 (10, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ741 : Fin 3 → Fin 1
s₄₅ₗ741 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 742: 路径 (10, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ742 : Fin 3 → Fin 1
s₄₅ₗ742 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 743: 路径 (10, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ743 : Fin 3 → Fin 1
s₄₅ₗ743 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 744: 路径 (10, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ744 : Fin 3 → Fin 1
s₄₅ₗ744 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 745: 路径 (10, 7, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ745 : Fin 1 → Fin 1
s₄₅ₗ745 = (λ { fzero → fzero })

--   叶 746: 路径 (10, 7, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ746 : Fin 1 → Fin 1
s₄₅ₗ746 = (λ { fzero → fzero })

--   叶 747: 路径 (10, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ747 : Fin 3 → Fin 1
s₄₅ₗ747 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 748: 路径 (10, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ748 : Fin 3 → Fin 1
s₄₅ₗ748 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 749: 路径 (10, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ749 : Fin 3 → Fin 1
s₄₅ₗ749 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 750: 路径 (10, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ750 : Fin 3 → Fin 1
s₄₅ₗ750 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 751: 路径 (10, 7, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ751 : Fin 1 → Fin 1
s₄₅ₗ751 = (λ { fzero → fzero })

--   叶 752: 路径 (10, 7, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ752 : Fin 1 → Fin 1
s₄₅ₗ752 = (λ { fzero → fzero })

--   叶 753: 路径 (10, 7, 5, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ753 : Fin 3 → Fin 1
s₄₅ₗ753 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 754: 路径 (10, 7, 5, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ754 : Fin 3 → Fin 1
s₄₅ₗ754 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 755: 路径 (10, 7, 5, 4, 4, 1, 1), 选格 [0, 1, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ755 : Fin 1 → Fin 3 → Trit
A₄₅ₗ755 fzero = vec₃ T₀ T₁ T₀
M₄₅ₗ755 : Fin 6 → Fin 7
M₄₅ₗ755 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ755 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ755 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ755 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₄₅ₗ755 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ755 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ755 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ755 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ755 q)) k)) ≡ T₀
orth₄₅ₗ755 fzero fzero = refl
orth₄₅ₗ755 fzero (fsuc fzero) = refl
orth₄₅ₗ755 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ755 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ755 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ755 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ755-inj : ∀ q q′ → M₄₅ₗ755 q ≡ M₄₅ₗ755 q′ → q ≡ q′
M₄₅ₗ755-inj fzero fzero refl = refl
M₄₅ₗ755-inj fzero (fsuc fzero) ()
M₄₅ₗ755-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ755-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ755-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ755-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ755-inj (fsuc fzero) fzero ()
M₄₅ₗ755-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ755-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ755-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ755-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ755-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ755-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ755-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ755-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ755-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ755-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ755-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ755-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ755-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ755 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ755 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ755 = line-bound≡ B₄₅ A₄₅ₗ755 6 refl

--   叶 756: 路径 (10, 7, 5, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ756 : Fin 1 → Fin 1
s₄₅ₗ756 = (λ { fzero → fzero })

--   叶 757: 路径 (10, 7, 5, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ757 : Fin 1 → Fin 1
s₄₅ₗ757 = (λ { fzero → fzero })

--   叶 758: 路径 (10, 7, 5, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ758 : Fin 3 → Fin 1
s₄₅ₗ758 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 759: 路径 (10, 7, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ759 : Fin 1 → Fin 3 → Trit
A₄₅ₗ759 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ759 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ759 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ759 fzero fzero = refl
orth₄₅ₗ759 fzero (fsuc fzero) = refl
orth₄₅ₗ759 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ759 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ759 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ759 = line-bound≡ B₄₅ A₄₅ₗ759 9 refl

--   叶 760: 路径 (10, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ760 : Fin 3 → Fin 1
s₄₅ₗ760 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 761: 路径 (10, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ761 : Fin 3 → Fin 1
s₄₅ₗ761 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 762: 路径 (10, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ762 : Fin 3 → Fin 1
s₄₅ₗ762 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 763: 路径 (10, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ763 : Fin 3 → Fin 1
s₄₅ₗ763 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 764: 路径 (10, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ764 : Fin 1 → Fin 1
s₄₅ₗ764 = (λ { fzero → fzero })

--   叶 765: 路径 (10, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ765 : Fin 1 → Fin 1
s₄₅ₗ765 = (λ { fzero → fzero })

--   叶 766: 路径 (10, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ766 : Fin 3 → Fin 1
s₄₅ₗ766 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 767: 路径 (10, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ767 : Fin 3 → Fin 1
s₄₅ₗ767 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 768: 路径 (10, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ768 : Fin 3 → Fin 1
s₄₅ₗ768 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 769: 路径 (10, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ769 : Fin 3 → Fin 1
s₄₅ₗ769 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 770: 路径 (10, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ770 : Fin 1 → Fin 1
s₄₅ₗ770 = (λ { fzero → fzero })

--   叶 771: 路径 (10, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ771 : Fin 1 → Fin 1
s₄₅ₗ771 = (λ { fzero → fzero })

--   叶 772: 路径 (10, 7, 6, 4, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ772 : Fin 3 → Fin 1
s₄₅ₗ772 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 773: 路径 (10, 7, 6, 4, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ773 : Fin 3 → Fin 1
s₄₅ₗ773 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 774: 路径 (10, 7, 6, 4, 4, 1, 1), 选格 [0, 1, 3, 4, 5, 6], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ774 : Fin 1 → Fin 3 → Trit
A₄₅ₗ774 fzero = vec₃ T₀ T₁ T₀
M₄₅ₗ774 : Fin 6 → Fin 7
M₄₅ₗ774 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ774 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
M₄₅ₗ774 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ774 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₄₅ₗ774 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ774 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ774 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ774 c k) ⊗ (ω₄₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ774 q)) k)) ≡ T₀
orth₄₅ₗ774 fzero fzero = refl
orth₄₅ₗ774 fzero (fsuc fzero) = refl
orth₄₅ₗ774 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ774 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ774 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ774 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ774-inj : ∀ q q′ → M₄₅ₗ774 q ≡ M₄₅ₗ774 q′ → q ≡ q′
M₄₅ₗ774-inj fzero fzero refl = refl
M₄₅ₗ774-inj fzero (fsuc fzero) ()
M₄₅ₗ774-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ774-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ774-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ774-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ774-inj (fsuc fzero) fzero ()
M₄₅ₗ774-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ774-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ774-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ774-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ774-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ774-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ774-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ774-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ774-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ774-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ774-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ774-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ774-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ774 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ774 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ774 = line-bound≡ B₄₅ A₄₅ₗ774 6 refl

--   叶 775: 路径 (10, 7, 6, 4, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ775 : Fin 1 → Fin 1
s₄₅ₗ775 = (λ { fzero → fzero })

--   叶 776: 路径 (10, 7, 6, 4, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ776 : Fin 1 → Fin 1
s₄₅ₗ776 = (λ { fzero → fzero })

--   叶 777: 路径 (10, 7, 6, 4, 4, 4), 选格 [3, 4, 5], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ777 : Fin 3 → Fin 1
s₄₅ₗ777 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 778: 路径 (10, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ778 : Fin 3 → Fin 1
s₄₅ₗ778 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 779: 路径 (10, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ779 : Fin 3 → Fin 1
s₄₅ₗ779 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 780: 路径 (10, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ780 : Fin 3 → Fin 1
s₄₅ₗ780 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 781: 路径 (10, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ781 : Fin 3 → Fin 1
s₄₅ₗ781 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 782: 路径 (10, 7, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ782 : Fin 1 → Fin 1
s₄₅ₗ782 = (λ { fzero → fzero })

--   叶 783: 路径 (10, 7, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ783 : Fin 1 → Fin 1
s₄₅ₗ783 = (λ { fzero → fzero })

--   叶 784: 路径 (10, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ784 : Fin 3 → Fin 1
s₄₅ₗ784 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 785: 路径 (10, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ785 : Fin 3 → Fin 1
s₄₅ₗ785 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 786: 路径 (10, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ786 : Fin 3 → Fin 1
s₄₅ₗ786 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 787: 路径 (10, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ787 : Fin 3 → Fin 1
s₄₅ₗ787 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 788: 路径 (10, 7, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ788 : Fin 1 → Fin 1
s₄₅ₗ788 = (λ { fzero → fzero })

--   叶 789: 路径 (10, 7, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ789 : Fin 1 → Fin 1
s₄₅ₗ789 = (λ { fzero → fzero })

--   叶 790: 路径 (10, 7, 6, 5, 4, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ790 : Fin 3 → Fin 1
s₄₅ₗ790 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 791: 路径 (10, 7, 6, 5, 4, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ791 : Fin 3 → Fin 1
s₄₅ₗ791 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 792: 路径 (10, 7, 6, 5, 4, 4, 1, 1), 选格 [0, 1, 4, 5, 6, 7], 直线, 基 A; 证书: 轨道 2（flatten, 6）
A₄₅ₗ792 : Fin 1 → Fin 3 → Trit
A₄₅ₗ792 fzero = vec₃ T₀ T₁ T₀
M₄₅ₗ792 : Fin 6 → Fin 8
M₄₅ₗ792 fzero = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
M₄₅ₗ792 (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
M₄₅ₗ792 (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc fzero)))
M₄₅ₗ792 (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc fzero))
M₄₅ₗ792 (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc fzero)
M₄₅ₗ792 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = fzero
orth₄₅ₗ792 : ∀ (c : Fin 1) (q : Fin 6) → sumFin (λ k → (A₄₅ₗ792 c k) ⊗ (ω₄₅ (path-nth ((((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc fzero)) ▷ (fsuc fzero)) (M₄₅ₗ792 q)) k)) ≡ T₀
orth₄₅ₗ792 fzero fzero = refl
orth₄₅ₗ792 fzero (fsuc fzero) = refl
orth₄₅ₗ792 fzero (fsuc (fsuc fzero)) = refl
orth₄₅ₗ792 fzero (fsuc (fsuc (fsuc fzero))) = refl
orth₄₅ₗ792 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
orth₄₅ₗ792 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
M₄₅ₗ792-inj : ∀ q q′ → M₄₅ₗ792 q ≡ M₄₅ₗ792 q′ → q ≡ q′
M₄₅ₗ792-inj fzero fzero refl = refl
M₄₅ₗ792-inj fzero (fsuc fzero) ()
M₄₅ₗ792-inj fzero (fsuc (fsuc fzero)) ()
M₄₅ₗ792-inj fzero (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ792-inj fzero (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ792-inj fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ792-inj (fsuc fzero) fzero ()
M₄₅ₗ792-inj (fsuc fzero) (fsuc fzero) refl = refl
M₄₅ₗ792-inj (fsuc fzero) (fsuc (fsuc fzero)) ()
M₄₅ₗ792-inj (fsuc fzero) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ792-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ792-inj (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ792-inj (fsuc (fsuc fzero)) fzero ()
M₄₅ₗ792-inj (fsuc (fsuc fzero)) (fsuc fzero) ()
M₄₅ₗ792-inj (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) refl = refl
M₄₅ₗ792-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ792-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ792-inj (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc fzero))) fzero ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) refl = refl
M₄₅ₗ792-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc fzero)))) fzero ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) refl = refl
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) ()
M₄₅ₗ792-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) refl = refl
hyp₄₅ₗ792 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ792 c k) ⊗ (T₄₅ k y z))) r → 6 ≤ r
hyp₄₅ₗ792 = line-bound≡ B₄₅ A₄₅ₗ792 6 refl

--   叶 793: 路径 (10, 7, 6, 5, 4, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ793 : Fin 1 → Fin 1
s₄₅ₗ793 = (λ { fzero → fzero })

--   叶 794: 路径 (10, 7, 6, 5, 4, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ794 : Fin 1 → Fin 1
s₄₅ₗ794 = (λ { fzero → fzero })

--   叶 795: 路径 (10, 7, 6, 5, 4, 4, 4), 选格 [4, 5, 6], 平面, 块 4; 证书: 轨道 12（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ795 : Fin 3 → Fin 1
s₄₅ₗ795 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 796: 路径 (10, 7, 6, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ796 : Fin 1 → Fin 3 → Trit
A₄₅ₗ796 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ796 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ796 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ796 fzero fzero = refl
orth₄₅ₗ796 fzero (fsuc fzero) = refl
orth₄₅ₗ796 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ796 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ796 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ796 = line-bound≡ B₄₅ A₄₅ₗ796 9 refl

--   叶 797: 路径 (10, 7, 6, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ797 : Fin 1 → Fin 3 → Trit
A₄₅ₗ797 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ797 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ797 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ797 fzero fzero = refl
orth₄₅ₗ797 fzero (fsuc fzero) = refl
orth₄₅ₗ797 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ797 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ797 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ797 = line-bound≡ B₄₅ A₄₅ₗ797 9 refl

--   叶 798: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ798 : Fin 2 → Fin 1
s₄₅ₗ798 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 799: 路径 (10, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ799 : Fin 3 → Fin 1
s₄₅ₗ799 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 800: 路径 (10, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ800 : Fin 3 → Fin 1
s₄₅ₗ800 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 801: 路径 (10, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ801 : Fin 3 → Fin 1
s₄₅ₗ801 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 802: 路径 (10, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ802 : Fin 3 → Fin 1
s₄₅ₗ802 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 803: 路径 (10, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ803 : Fin 1 → Fin 1
s₄₅ₗ803 = (λ { fzero → fzero })

--   叶 804: 路径 (10, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ804 : Fin 1 → Fin 1
s₄₅ₗ804 = (λ { fzero → fzero })

--   叶 805: 路径 (10, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ805 : Fin 3 → Fin 1
s₄₅ₗ805 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 806: 路径 (10, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ806 : Fin 3 → Fin 1
s₄₅ₗ806 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 807: 路径 (10, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ807 : Fin 3 → Fin 1
s₄₅ₗ807 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 808: 路径 (10, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ808 : Fin 3 → Fin 1
s₄₅ₗ808 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 809: 路径 (10, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ809 : Fin 1 → Fin 1
s₄₅ₗ809 = (λ { fzero → fzero })

--   叶 810: 路径 (10, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ810 : Fin 1 → Fin 1
s₄₅ₗ810 = (λ { fzero → fzero })

--   叶 811: 路径 (10, 8, 4, 4), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ811 : Fin 1 → Fin 3 → Trit
A₄₅ₗ811 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ811 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ811 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ811 fzero fzero = refl
orth₄₅ₗ811 fzero (fsuc fzero) = refl
orth₄₅ₗ811 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ811 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ811 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ811 = line-bound≡ B₄₅ A₄₅ₗ811 9 refl

--   叶 812: 路径 (10, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ812 : Fin 3 → Fin 1
s₄₅ₗ812 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 813: 路径 (10, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ813 : Fin 3 → Fin 1
s₄₅ₗ813 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 814: 路径 (10, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ814 : Fin 3 → Fin 1
s₄₅ₗ814 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 815: 路径 (10, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ815 : Fin 3 → Fin 1
s₄₅ₗ815 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 816: 路径 (10, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ816 : Fin 1 → Fin 1
s₄₅ₗ816 = (λ { fzero → fzero })

--   叶 817: 路径 (10, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ817 : Fin 1 → Fin 1
s₄₅ₗ817 = (λ { fzero → fzero })

--   叶 818: 路径 (10, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ818 : Fin 3 → Fin 1
s₄₅ₗ818 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 819: 路径 (10, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ819 : Fin 3 → Fin 1
s₄₅ₗ819 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 820: 路径 (10, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ820 : Fin 3 → Fin 1
s₄₅ₗ820 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 821: 路径 (10, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ821 : Fin 3 → Fin 1
s₄₅ₗ821 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 822: 路径 (10, 8, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ822 : Fin 1 → Fin 1
s₄₅ₗ822 = (λ { fzero → fzero })

--   叶 823: 路径 (10, 8, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ823 : Fin 1 → Fin 1
s₄₅ₗ823 = (λ { fzero → fzero })

--   叶 824: 路径 (10, 8, 5, 4, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ824 : Fin 1 → Fin 3 → Trit
A₄₅ₗ824 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ824 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ824 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ824 fzero fzero = refl
orth₄₅ₗ824 fzero (fsuc fzero) = refl
orth₄₅ₗ824 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ824 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ824 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ824 = line-bound≡ B₄₅ A₄₅ₗ824 9 refl

--   叶 825: 路径 (10, 8, 5, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ825 : Fin 1 → Fin 3 → Trit
A₄₅ₗ825 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ825 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ825 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ825 fzero fzero = refl
orth₄₅ₗ825 fzero (fsuc fzero) = refl
orth₄₅ₗ825 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ825 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ825 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ825 = line-bound≡ B₄₅ A₄₅ₗ825 9 refl

--   叶 826: 路径 (10, 8, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ826 : Fin 1 → Fin 3 → Trit
A₄₅ₗ826 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ826 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ826 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ826 fzero fzero = refl
orth₄₅ₗ826 fzero (fsuc fzero) = refl
orth₄₅ₗ826 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ826 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ826 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ826 = line-bound≡ B₄₅ A₄₅ₗ826 9 refl

--   叶 827: 路径 (10, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ827 : Fin 3 → Fin 1
s₄₅ₗ827 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 828: 路径 (10, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ828 : Fin 3 → Fin 1
s₄₅ₗ828 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 829: 路径 (10, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ829 : Fin 3 → Fin 1
s₄₅ₗ829 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 830: 路径 (10, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ830 : Fin 3 → Fin 1
s₄₅ₗ830 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 831: 路径 (10, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ831 : Fin 1 → Fin 1
s₄₅ₗ831 = (λ { fzero → fzero })

--   叶 832: 路径 (10, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ832 : Fin 1 → Fin 1
s₄₅ₗ832 = (λ { fzero → fzero })

--   叶 833: 路径 (10, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ833 : Fin 3 → Fin 1
s₄₅ₗ833 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 834: 路径 (10, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ834 : Fin 3 → Fin 1
s₄₅ₗ834 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 835: 路径 (10, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ835 : Fin 3 → Fin 1
s₄₅ₗ835 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 836: 路径 (10, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ836 : Fin 3 → Fin 1
s₄₅ₗ836 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 837: 路径 (10, 8, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ837 : Fin 1 → Fin 1
s₄₅ₗ837 = (λ { fzero → fzero })

--   叶 838: 路径 (10, 8, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ838 : Fin 1 → Fin 1
s₄₅ₗ838 = (λ { fzero → fzero })

--   叶 839: 路径 (10, 8, 7, 4, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ839 : Fin 1 → Fin 3 → Trit
A₄₅ₗ839 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ839 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ839 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ839 fzero fzero = refl
orth₄₅ₗ839 fzero (fsuc fzero) = refl
orth₄₅ₗ839 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ839 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ839 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ839 = line-bound≡ B₄₅ A₄₅ₗ839 9 refl

--   叶 840: 路径 (10, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ840 : Fin 3 → Fin 1
s₄₅ₗ840 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 841: 路径 (10, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ841 : Fin 3 → Fin 1
s₄₅ₗ841 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 842: 路径 (10, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ842 : Fin 3 → Fin 1
s₄₅ₗ842 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 843: 路径 (10, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ843 : Fin 3 → Fin 1
s₄₅ₗ843 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 844: 路径 (10, 8, 7, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ844 : Fin 1 → Fin 1
s₄₅ₗ844 = (λ { fzero → fzero })

--   叶 845: 路径 (10, 8, 7, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ845 : Fin 1 → Fin 1
s₄₅ₗ845 = (λ { fzero → fzero })

--   叶 846: 路径 (10, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ846 : Fin 3 → Fin 1
s₄₅ₗ846 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 847: 路径 (10, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ847 : Fin 3 → Fin 1
s₄₅ₗ847 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 848: 路径 (10, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ848 : Fin 3 → Fin 1
s₄₅ₗ848 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 849: 路径 (10, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ849 : Fin 3 → Fin 1
s₄₅ₗ849 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 850: 路径 (10, 8, 7, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ850 : Fin 1 → Fin 1
s₄₅ₗ850 = (λ { fzero → fzero })

--   叶 851: 路径 (10, 8, 7, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ851 : Fin 1 → Fin 1
s₄₅ₗ851 = (λ { fzero → fzero })

--   叶 852: 路径 (10, 8, 7, 5, 4, 4), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ852 : Fin 1 → Fin 3 → Trit
A₄₅ₗ852 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ852 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ852 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ852 fzero fzero = refl
orth₄₅ₗ852 fzero (fsuc fzero) = refl
orth₄₅ₗ852 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ852 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ852 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ852 = line-bound≡ B₄₅ A₄₅ₗ852 9 refl

--   叶 853: 路径 (10, 8, 7, 5, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ853 : Fin 1 → Fin 3 → Trit
A₄₅ₗ853 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ853 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ853 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ853 fzero fzero = refl
orth₄₅ₗ853 fzero (fsuc fzero) = refl
orth₄₅ₗ853 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ853 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ853 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ853 = line-bound≡ B₄₅ A₄₅ₗ853 9 refl

--   叶 854: 路径 (10, 8, 7, 6), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ854 : Fin 1 → Fin 3 → Trit
A₄₅ₗ854 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ854 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ854 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ854 fzero fzero = refl
orth₄₅ₗ854 fzero (fsuc fzero) = refl
orth₄₅ₗ854 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ854 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ854 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ854 = line-bound≡ B₄₅ A₄₅ₗ854 9 refl

--   叶 855: 路径 (10, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ855 : Fin 2 → Fin 1
s₄₅ₗ855 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 856: 路径 (10, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ856 : Fin 2 → Fin 1
s₄₅ₗ856 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 857: 路径 (10, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ857 : Fin 3 → Fin 1
s₄₅ₗ857 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 858: 路径 (10, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ858 : Fin 3 → Fin 1
s₄₅ₗ858 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 859: 路径 (10, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ859 : Fin 3 → Fin 1
s₄₅ₗ859 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 860: 路径 (10, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ860 : Fin 3 → Fin 1
s₄₅ₗ860 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 861: 路径 (10, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ861 : Fin 1 → Fin 1
s₄₅ₗ861 = (λ { fzero → fzero })

--   叶 862: 路径 (10, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ862 : Fin 1 → Fin 1
s₄₅ₗ862 = (λ { fzero → fzero })

--   叶 863: 路径 (10, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ863 : Fin 3 → Fin 1
s₄₅ₗ863 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 864: 路径 (10, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ864 : Fin 3 → Fin 1
s₄₅ₗ864 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 865: 路径 (10, 9, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ865 : Fin 3 → Fin 1
s₄₅ₗ865 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 866: 路径 (10, 9, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ866 : Fin 3 → Fin 1
s₄₅ₗ866 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 867: 路径 (10, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ867 : Fin 1 → Fin 1
s₄₅ₗ867 = (λ { fzero → fzero })

--   叶 868: 路径 (10, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ868 : Fin 1 → Fin 1
s₄₅ₗ868 = (λ { fzero → fzero })

--   叶 869: 路径 (10, 9, 4, 4), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ869 : Fin 1 → Fin 3 → Trit
A₄₅ₗ869 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ869 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ869 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ869 fzero fzero = refl
orth₄₅ₗ869 fzero (fsuc fzero) = refl
orth₄₅ₗ869 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ869 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ869 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ869 = line-bound≡ B₄₅ A₄₅ₗ869 9 refl

--   叶 870: 路径 (10, 9, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ870 : Fin 1 → Fin 3 → Trit
A₄₅ₗ870 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ870 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ870 c k) ⊗ (ω₄₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ870 fzero fzero = refl
orth₄₅ₗ870 fzero (fsuc fzero) = refl
orth₄₅ₗ870 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ870 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ870 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ870 = line-bound≡ B₄₅ A₄₅ₗ870 9 refl

--   叶 871: 路径 (10, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ871 : Fin 3 → Fin 1
s₄₅ₗ871 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 872: 路径 (10, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ872 : Fin 3 → Fin 1
s₄₅ₗ872 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 873: 路径 (10, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ873 : Fin 3 → Fin 1
s₄₅ₗ873 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 874: 路径 (10, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ874 : Fin 3 → Fin 1
s₄₅ₗ874 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 875: 路径 (10, 9, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ875 : Fin 1 → Fin 1
s₄₅ₗ875 = (λ { fzero → fzero })

--   叶 876: 路径 (10, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ876 : Fin 1 → Fin 1
s₄₅ₗ876 = (λ { fzero → fzero })

--   叶 877: 路径 (10, 9, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ877 : Fin 3 → Fin 1
s₄₅ₗ877 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 878: 路径 (10, 9, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ878 : Fin 3 → Fin 1
s₄₅ₗ878 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 879: 路径 (10, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ879 : Fin 3 → Fin 1
s₄₅ₗ879 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 880: 路径 (10, 9, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ880 : Fin 3 → Fin 1
s₄₅ₗ880 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 881: 路径 (10, 9, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ881 : Fin 1 → Fin 1
s₄₅ₗ881 = (λ { fzero → fzero })

--   叶 882: 路径 (10, 9, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ882 : Fin 1 → Fin 1
s₄₅ₗ882 = (λ { fzero → fzero })

--   叶 883: 路径 (10, 9, 6, 4, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ883 : Fin 1 → Fin 3 → Trit
A₄₅ₗ883 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ883 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ883 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ883 fzero fzero = refl
orth₄₅ₗ883 fzero (fsuc fzero) = refl
orth₄₅ₗ883 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ883 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ883 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ883 = line-bound≡ B₄₅ A₄₅ₗ883 9 refl

--   叶 884: 路径 (10, 9, 6, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ884 : Fin 1 → Fin 3 → Trit
A₄₅ₗ884 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ884 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ884 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ884 fzero fzero = refl
orth₄₅ₗ884 fzero (fsuc fzero) = refl
orth₄₅ₗ884 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ884 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ884 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ884 = line-bound≡ B₄₅ A₄₅ₗ884 9 refl

--   叶 885: 路径 (10, 9, 6, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ885 : Fin 1 → Fin 3 → Trit
A₄₅ₗ885 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ885 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ885 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ885 fzero fzero = refl
orth₄₅ₗ885 fzero (fsuc fzero) = refl
orth₄₅ₗ885 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ885 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ885 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ885 = line-bound≡ B₄₅ A₄₅ₗ885 9 refl

--   叶 886: 路径 (10, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ886 : Fin 3 → Fin 1
s₄₅ₗ886 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 887: 路径 (10, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ887 : Fin 3 → Fin 1
s₄₅ₗ887 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 888: 路径 (10, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ888 : Fin 3 → Fin 1
s₄₅ₗ888 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 889: 路径 (10, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ889 : Fin 3 → Fin 1
s₄₅ₗ889 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 890: 路径 (10, 9, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ890 : Fin 1 → Fin 1
s₄₅ₗ890 = (λ { fzero → fzero })

--   叶 891: 路径 (10, 9, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ891 : Fin 1 → Fin 1
s₄₅ₗ891 = (λ { fzero → fzero })

--   叶 892: 路径 (10, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ892 : Fin 3 → Fin 1
s₄₅ₗ892 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 893: 路径 (10, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ893 : Fin 3 → Fin 1
s₄₅ₗ893 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 894: 路径 (10, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ894 : Fin 3 → Fin 1
s₄₅ₗ894 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 895: 路径 (10, 9, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ895 : Fin 3 → Fin 1
s₄₅ₗ895 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 896: 路径 (10, 9, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ896 : Fin 1 → Fin 1
s₄₅ₗ896 = (λ { fzero → fzero })

--   叶 897: 路径 (10, 9, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ897 : Fin 1 → Fin 1
s₄₅ₗ897 = (λ { fzero → fzero })

--   叶 898: 路径 (10, 9, 7, 4, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ898 : Fin 1 → Fin 3 → Trit
A₄₅ₗ898 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ898 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ898 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ898 fzero fzero = refl
orth₄₅ₗ898 fzero (fsuc fzero) = refl
orth₄₅ₗ898 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ898 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ898 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ898 = line-bound≡ B₄₅ A₄₅ₗ898 9 refl

--   叶 899: 路径 (10, 9, 7, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ899 : Fin 1 → Fin 3 → Trit
A₄₅ₗ899 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ899 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ899 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ899 fzero fzero = refl
orth₄₅ₗ899 fzero (fsuc fzero) = refl
orth₄₅ₗ899 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ899 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ899 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ899 = line-bound≡ B₄₅ A₄₅ₗ899 9 refl

--   叶 900: 路径 (10, 9, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ900 : Fin 3 → Fin 1
s₄₅ₗ900 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 901: 路径 (10, 9, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ901 : Fin 3 → Fin 1
s₄₅ₗ901 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 902: 路径 (10, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ902 : Fin 3 → Fin 1
s₄₅ₗ902 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 903: 路径 (10, 9, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ903 : Fin 3 → Fin 1
s₄₅ₗ903 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 904: 路径 (10, 9, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ904 : Fin 1 → Fin 1
s₄₅ₗ904 = (λ { fzero → fzero })

--   叶 905: 路径 (10, 9, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ905 : Fin 1 → Fin 1
s₄₅ₗ905 = (λ { fzero → fzero })

--   叶 906: 路径 (10, 9, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ906 : Fin 3 → Fin 1
s₄₅ₗ906 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 907: 路径 (10, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ907 : Fin 3 → Fin 1
s₄₅ₗ907 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 908: 路径 (10, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ908 : Fin 3 → Fin 1
s₄₅ₗ908 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 909: 路径 (10, 9, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ909 : Fin 3 → Fin 1
s₄₅ₗ909 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 910: 路径 (10, 9, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ910 : Fin 1 → Fin 1
s₄₅ₗ910 = (λ { fzero → fzero })

--   叶 911: 路径 (10, 9, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ911 : Fin 1 → Fin 1
s₄₅ₗ911 = (λ { fzero → fzero })

--   叶 912: 路径 (10, 9, 7, 6, 4, 4), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ912 : Fin 1 → Fin 3 → Trit
A₄₅ₗ912 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ912 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ912 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ912 fzero fzero = refl
orth₄₅ₗ912 fzero (fsuc fzero) = refl
orth₄₅ₗ912 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ912 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ912 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ912 = line-bound≡ B₄₅ A₄₅ₗ912 9 refl

--   叶 913: 路径 (10, 9, 7, 6, 5), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ913 : Fin 1 → Fin 3 → Trit
A₄₅ₗ913 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ913 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ913 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ913 fzero fzero = refl
orth₄₅ₗ913 fzero (fsuc fzero) = refl
orth₄₅ₗ913 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ913 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ913 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ913 = line-bound≡ B₄₅ A₄₅ₗ913 9 refl

--   叶 914: 路径 (10, 9, 7, 6, 6), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ914 : Fin 1 → Fin 3 → Trit
A₄₅ₗ914 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ914 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ914 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ914 fzero fzero = refl
orth₄₅ₗ914 fzero (fsuc fzero) = refl
orth₄₅ₗ914 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ914 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ914 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ914 = line-bound≡ B₄₅ A₄₅ₗ914 9 refl

--   叶 915: 路径 (10, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ915 : Fin 2 → Fin 1
s₄₅ₗ915 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 916: 路径 (10, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ916 : Fin 3 → Fin 1
s₄₅ₗ916 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 917: 路径 (10, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ917 : Fin 3 → Fin 1
s₄₅ₗ917 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 918: 路径 (10, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ918 : Fin 3 → Fin 1
s₄₅ₗ918 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 919: 路径 (10, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ919 : Fin 3 → Fin 1
s₄₅ₗ919 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 920: 路径 (10, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ920 : Fin 1 → Fin 1
s₄₅ₗ920 = (λ { fzero → fzero })

--   叶 921: 路径 (10, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ921 : Fin 1 → Fin 1
s₄₅ₗ921 = (λ { fzero → fzero })

--   叶 922: 路径 (10, 9, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ922 : Fin 3 → Fin 1
s₄₅ₗ922 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 923: 路径 (10, 9, 8, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ923 : Fin 3 → Fin 1
s₄₅ₗ923 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 924: 路径 (10, 9, 8, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ924 : Fin 3 → Fin 1
s₄₅ₗ924 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 925: 路径 (10, 9, 8, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ925 : Fin 3 → Fin 1
s₄₅ₗ925 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 926: 路径 (10, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ926 : Fin 1 → Fin 1
s₄₅ₗ926 = (λ { fzero → fzero })

--   叶 927: 路径 (10, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ927 : Fin 1 → Fin 1
s₄₅ₗ927 = (λ { fzero → fzero })

--   叶 928: 路径 (10, 9, 8, 4, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ928 : Fin 1 → Fin 3 → Trit
A₄₅ₗ928 fzero = vec₃ T₂ T₁ T₀
orth₄₅ₗ928 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ928 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ928 fzero fzero = refl
orth₄₅ₗ928 fzero (fsuc fzero) = refl
orth₄₅ₗ928 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ928 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ928 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ928 = line-bound≡ B₄₅ A₄₅ₗ928 9 refl

--   叶 929: 路径 (10, 9, 8, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ929 : Fin 1 → Fin 3 → Trit
A₄₅ₗ929 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ929 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ929 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ929 fzero fzero = refl
orth₄₅ₗ929 fzero (fsuc fzero) = refl
orth₄₅ₗ929 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ929 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ929 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ929 = line-bound≡ B₄₅ A₄₅ₗ929 9 refl

--   叶 930: 路径 (10, 9, 8, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ930 : Fin 1 → Fin 3 → Trit
A₄₅ₗ930 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ930 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ930 c k) ⊗ (ω₄₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ930 fzero fzero = refl
orth₄₅ₗ930 fzero (fsuc fzero) = refl
orth₄₅ₗ930 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ930 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ930 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ930 = line-bound≡ B₄₅ A₄₅ₗ930 9 refl

--   叶 931: 路径 (10, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ931 : Fin 3 → Fin 1
s₄₅ₗ931 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 932: 路径 (10, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ932 : Fin 3 → Fin 1
s₄₅ₗ932 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 933: 路径 (10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ933 : Fin 3 → Fin 1
s₄₅ₗ933 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 934: 路径 (10, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ934 : Fin 3 → Fin 1
s₄₅ₗ934 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 935: 路径 (10, 9, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ935 : Fin 1 → Fin 1
s₄₅ₗ935 = (λ { fzero → fzero })

--   叶 936: 路径 (10, 9, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ936 : Fin 1 → Fin 1
s₄₅ₗ936 = (λ { fzero → fzero })

--   叶 937: 路径 (10, 9, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ937 : Fin 3 → Fin 1
s₄₅ₗ937 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 938: 路径 (10, 9, 8, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ938 : Fin 3 → Fin 1
s₄₅ₗ938 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 939: 路径 (10, 9, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 5（forced, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ939 : Fin 3 → Fin 1
s₄₅ₗ939 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 940: 路径 (10, 9, 8, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₄₅ₗ940 : Fin 3 → Fin 1
s₄₅ₗ940 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 941: 路径 (10, 9, 8, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ941 : Fin 1 → Fin 1
s₄₅ₗ941 = (λ { fzero → fzero })

--   叶 942: 路径 (10, 9, 8, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₄₅ₗ942 : Fin 1 → Fin 1
s₄₅ₗ942 = (λ { fzero → fzero })

--   叶 943: 路径 (10, 9, 8, 7, 4, 4), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ943 : Fin 1 → Fin 3 → Trit
A₄₅ₗ943 fzero = vec₃ T₁ T₁ T₀
orth₄₅ₗ943 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ943 c k) ⊗ (ω₄₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ943 fzero fzero = refl
orth₄₅ₗ943 fzero (fsuc fzero) = refl
orth₄₅ₗ943 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ943 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ943 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ943 = line-bound≡ B₄₅ A₄₅ₗ943 9 refl

--   叶 944: 路径 (10, 9, 8, 7, 5), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ944 : Fin 1 → Fin 3 → Trit
A₄₅ₗ944 fzero = vec₃ T₂ T₂ T₁
orth₄₅ₗ944 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ944 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₄₅ₗ944 fzero fzero = refl
orth₄₅ₗ944 fzero (fsuc fzero) = refl
orth₄₅ₗ944 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ944 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ944 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ944 = line-bound≡ B₄₅ A₄₅ₗ944 9 refl

--   叶 945: 路径 (10, 9, 8, 7, 6), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₄₅ₗ945 : Fin 1 → Fin 3 → Trit
A₄₅ₗ945 fzero = vec₃ T₂ T₁ T₁
orth₄₅ₗ945 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₄₅ₗ945 c k) ⊗ (ω₄₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₄₅ₗ945 fzero fzero = refl
orth₄₅ₗ945 fzero (fsuc fzero) = refl
orth₄₅ₗ945 fzero (fsuc (fsuc fzero)) = refl
hyp₄₅ₗ945 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₄₅ₗ945 c k) ⊗ (T₄₅ k y z))) r → 9 ≤ r
hyp₄₅ₗ945 = line-bound≡ B₄₅ A₄₅ₗ945 9 refl

--   叶 946: 路径 (10, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ946 : Fin 2 → Fin 1
s₄₅ₗ946 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 947: 路径 (10, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ947 : Fin 2 → Fin 1
s₄₅ₗ947 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 948: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₄₅ₗ948 : Fin 2 → Fin 1
s₄₅ₗ948 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 949: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₄₅ₗ949 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₄₅ₚ10 c k) ⊗ (ω₄₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₄₅ₗ949 fzero fzero = refl
orth₄₅ₗ949 fzero (fsuc fzero) = refl
orth₄₅ₗ949 (fsuc fzero) fzero = refl
orth₄₅ₗ949 (fsuc fzero) (fsuc fzero) = refl

sub₄₅k₀t₁₀ : BT 13 12 3 ω₄₅ (Pos 3) (Out 3) T₄₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))
sub₄₅k₀t₁₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₄₅ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₄₅ₗ949 10 hyp₄₅ₚ10 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ948 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ947 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ946 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₄₅ₗ945 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ945 9 hyp₄₅ₗ945 ≤-refl
              , leaf 1 3 A₄₅ₗ944 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ944 9 hyp₄₅ₗ944 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ943 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ943 9 hyp₄₅ₗ943 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ942 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ941 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ940 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ939 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ938 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ937 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ936 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ935 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ934 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ933 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ932 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ931 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ930 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ930 9 hyp₄₅ₗ930 ≤-refl
           , leaf 1 3 A₄₅ₗ929 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ929 9 hyp₄₅ₗ929 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ928 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ928 9 hyp₄₅ₗ928 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ927 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ926 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ925 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ924 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ923 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ922 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ921 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ920 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ919 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ918 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ917 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ916 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ915 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ914 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ914 9 hyp₄₅ₗ914 ≤-refl
              , leaf 1 3 A₄₅ₗ913 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ913 9 hyp₄₅ₗ913 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ912 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ912 9 hyp₄₅ₗ912 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ911 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ910 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ909 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ908 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ907 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ906 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ905 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ904 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ903 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ902 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ901 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ900 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₄₅ₗ899 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ899 9 hyp₄₅ₗ899 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ898 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ898 9 hyp₄₅ₗ898 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ897 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ896 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ895 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ894 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ893 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ892 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ891 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ890 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ889 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ888 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ887 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ886 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ885 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ885 9 hyp₄₅ₗ885 ≤-refl
           , leaf 1 3 A₄₅ₗ884 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ884 9 hyp₄₅ₗ884 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ883 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ883 9 hyp₄₅ₗ883 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ882 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ881 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ880 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ879 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ878 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ877 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ876 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ875 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ874 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ873 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ872 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ871 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₄₅ₗ870 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ870 9 hyp₄₅ₗ870 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ869 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ869 9 hyp₄₅ₗ869 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ868 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ867 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ866 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ865 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ864 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ863 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ862 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ861 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ860 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ859 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ858 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ857 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ856 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ855 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₄₅ₗ854 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ854 9 hyp₄₅ₗ854 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ853 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ853 9 hyp₄₅ₗ853 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 3 A₄₅ₗ852 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ852 9 hyp₄₅ₗ852 ≤-refl
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ851 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ850 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ849 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ848 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ847 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ846 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ845 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ844 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ843 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ842 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ841 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ840 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ839 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ839 9 hyp₄₅ₗ839 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ838 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ837 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ836 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ835 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ834 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ833 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ832 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ831 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ830 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ829 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ828 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ827 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₄₅ₗ826 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ826 9 hyp₄₅ₗ826 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ825 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ825 9 hyp₄₅ₗ825 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ824 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ824 9 hyp₄₅ₗ824 ≤-refl
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ823 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ822 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ821 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ820 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ819 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ818 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ817 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ816 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ815 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ814 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ813 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ812 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ811 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ811 9 hyp₄₅ₗ811 ≤-refl
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ810 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ809 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ808 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ807 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ806 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ805 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ804 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ803 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ802 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ801 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ800 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ799 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₄₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₄₅ₗ798 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ797 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ797 9 hyp₄₅ₗ797 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (leaf 1 3 A₄₅ₗ796 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ796 9 hyp₄₅ₗ796 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ795 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ794 (λ { fzero → refl }) ≤-refl)
                    , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ793 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (leaf 1 6 A₄₅ₗ792 (M₄₅ₗ792) (M₄₅ₗ792-inj) orth₄₅ₗ792 6 hyp₄₅ₗ792 ≤-refl
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ791 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ790 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ789 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ788 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ787 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ786 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ785 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ784 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ783 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ782 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ781 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ780 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ779 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ778 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ777 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ776 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ775 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₄₅ₗ774 (M₄₅ₗ774) (M₄₅ₗ774-inj) orth₄₅ₗ774 6 hyp₄₅ₗ774 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ773 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ772 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ771 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ770 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ769 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ768 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ767 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ766 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ765 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ764 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ763 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ762 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ761 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ760 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ759 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ759 9 hyp₄₅ₗ759 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ758 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ757 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ756 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (leaf 1 6 A₄₅ₗ755 (M₄₅ₗ755) (M₄₅ₗ755-inj) orth₄₅ₗ755 6 hyp₄₅ₗ755 ≤-refl
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ754 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ753 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ752 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ751 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ750 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ749 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ748 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ747 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ746 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ745 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ744 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ743 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ742 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ741 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ740 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ739 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ738 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (leaf 1 6 A₄₅ₗ737 (M₄₅ₗ737) (M₄₅ₗ737-inj) orth₄₅ₗ737 6 hyp₄₅ₗ737 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ736 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ735 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ734 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ733 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ732 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ731 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ730 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ729 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ728 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ727 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ726 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ725 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ724 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ723 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ722 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ722 9 hyp₄₅ₗ722 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 1 3 A₄₅ₗ721 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ721 9 hyp₄₅ₗ721 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ720 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ719 (λ { fzero → refl }) ≤-refl)
                 , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ718 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ717 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ716 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ715 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ714 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ713 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ712 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ710 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ709 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ708 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ707 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ706 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ705 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ704 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ702 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ701 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ700 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ699 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ698 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ697 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ696 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ694 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ693 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ692 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ690 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ689 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ688 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ687 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ686 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ685 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ684 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ683 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 1 3 A₄₅ₗ682 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₄₅ₗ682 9 hyp₄₅ₗ682 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ681 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ680 (λ { fzero → refl }) ≤-refl)
              , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ679 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ677 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ676 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ675 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ674 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ673 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ672 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ671 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ670 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ669 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ668 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ667 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ666 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ665 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ664 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ663 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ4 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ662 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ661 (λ { fzero → refl }) ≤-refl)
           , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ660 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ658 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ657 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ656 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ655 (λ { fzero → refl }) ≤-refl)
        , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ654 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ652 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ650 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₄₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ649 (λ { fzero → refl }) ≤-refl)
     , (lf₄₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₄₅ₗ648 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ647 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ645 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₄₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₄₅ₗ644 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

